#!/usr/bin/env bash
set -euo pipefail
cd -P "$(dirname "${BASH_SOURCE[0]}")/.."
case "${1:-}" in
  "") config=comparators/comparator.json; options=() ;;
  --independent) config=comparators/lean4lean.json; options=() ;;
  --paranoid) config=comparators/comparator.json; options=(--paranoid) ;;
  *) printf 'Usage: %s [--independent | --paranoid]\n' "$0" >&2; exit 2 ;;
esac
[[ $# -le 1 ]] || exit 2

python3 -B verification/check.py
if [[ "$(uname -s)" != Linux ]] || ! sandbox=$(command -v "${COMPARATOR_BWRAP:-bwrap}"); then
  printf 'Comparator requires Linux with Bubblewrap available.\n' >&2
  exit 2
fi
sandbox=$(realpath "$sandbox")
export COMPARATOR_BWRAP="$sandbox"
lean_prefix=$(lean --print-prefix)
export PATH="$lean_prefix/bin:$PATH"
if [[ "$(lean --version)" != *"version 4.36.0-rc2,"*"commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a,"* ]]; then
  printf 'Expected the exact Lean release selected by lean-toolchain.\n' >&2
  exit 2
fi
lake_bin=$(command -v lake)

# Comparator clears most of the child environment. CPU affinity is inherited.
cpu_list=$(python3 - <<'PY'
import os
from pathlib import Path

cpus = sorted(os.sched_getaffinity(0))
limit = int(os.environ.get("HEAT_FLOW_CHECK_CPUS", "2"))
if limit < 1:
    raise SystemExit("HEAT_FLOW_CHECK_CPUS must be a positive integer.")
quota_path = Path("/sys/fs/cgroup/cpu.max")
if quota_path.is_file():
    quota, period = quota_path.read_text().split()
    if quota != "max":
        limit = min(limit, max(1, int(quota) // int(period)))
print(",".join(map(str, cpus[:limit])))
PY
)
export LEAN_NUM_THREADS="$(awk -F, '{print NF}' <<< "$cpu_list")"
export XDG_CACHE_HOME="$PWD/.lake/release-verification/cache"
mkdir -p .lake/release-verification
logs=$(mktemp -d .lake/release-verification/comparator.XXXXXX)
outer_tmp=
finish() {
  local status=$?
  printf 'overall\t%s\n' "$status" >> "$logs/status.tsv"
  if [[ -n "$outer_tmp" ]]; then
    rmdir "$outer_tmp" 2>/dev/null || true
  fi
}
trap finish EXIT
printf 'Verification evidence: %s\n' "$logs"

run() {
  local name=$1 status=0
  shift
  printf '%q ' "$@" > "$logs/$name.command"
  printf '\n' >> "$logs/$name.command"
  taskset --cpu-list "$cpu_list" "$@" > "$logs/$name.log" 2>&1 || status=$?
  printf '%s\t%s\n' "$name" "$status" | tee -a "$logs/status.tsv"
  tail -n 12 "$logs/$name.log"
  return "$status"
}

outer=()
if [[ ! -d /run/user ]]; then
  # Supply the mount point in a private namespace. Lake's own sandbox stays on.
  outer_tmp=$(mktemp -d "$PWD/.lake/comparator-tmp.XXXXXX")
  outer=("$sandbox" --ro-bind / / --tmpfs /run --dir /run/user
    --bind "$outer_tmp" /tmp --ro-bind "$PWD" "$PWD" --bind "$PWD/.lake" "$PWD/.lake"
    --ro-bind "$lean_prefix" "$lean_prefix" --ro-bind "$lake_bin" "$lake_bin"
    --proc /proc --dev /dev --unshare-all --share-net --die-with-parent --chdir "$PWD" --)
fi

run toolchain lean --version
run sandbox "${outer[@]}" "$sandbox" --ro-bind / / --tmpfs /run/user \
  --unshare-all --proc /proc --dev /dev -- /bin/true
run comparator timeout "${COMPARATOR_TIMEOUT:-90m}" "${outer[@]}" "$lake_bin" \
  comparator --config "$config" "${options[@]}"
run solution-axioms "$lake_bin" env lean comparators/Axioms.lean
run axiom-policy python3 -B verification/check.py --axiom-scope solution \
  --axiom-log "$logs/solution-axioms.log"
