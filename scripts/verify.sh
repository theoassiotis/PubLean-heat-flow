#!/usr/bin/env bash
set -euo pipefail
cd -P "$(dirname "${BASH_SOURCE[0]}")/.."
if (( $# )); then
  printf 'Usage: %s\n' "$0" >&2
  exit 2
fi

python3 -B verification/check.py
lean_prefix=$(lean --print-prefix)
export PATH="$lean_prefix/bin:$PATH"
if [[ "$(lean --version)" != *"version 4.36.0-rc2,"*"commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a,"* ]]; then
  printf 'Expected the exact Lean release selected by lean-toolchain.\n' >&2
  exit 2
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export XDG_CACHE_HOME="$PWD/.lake/release-verification/cache"
mkdir -p .lake/release-verification
logs=$(mktemp -d .lake/release-verification/build.XXXXXX)
trap 'status=$?; printf "overall\t%s\n" "$status" >> "$logs/status.tsv"' EXIT

run() {
  local name=$1 status=0
  shift
  printf '%q ' "$@" > "$logs/$name.command"
  printf '\n' >> "$logs/$name.command"
  "$@" > "$logs/$name.log" 2>&1 || status=$?
  printf '%s\t%s\n' "$name" "$status" | tee -a "$logs/status.tsv"
  tail -n 12 "$logs/$name.log"
  return "$status"
}

printf 'Verification evidence: %s\n' "$logs"
run toolchain lean --version
run production-build lake build
run statements-and-axioms lake env lean verification/Check.lean
run axiom-policy python3 -B verification/check.py --axiom-log "$logs/statements-and-axioms.log"
