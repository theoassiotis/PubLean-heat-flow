# Verification report

The static release checks apply to the source snapshot in
[verification/source.json](verification/source.json) for
arXiv:2608.05185v2. The archived runtime evidence applies to the recorded
statement types and their underlying production proof sources at the same
Lean and dependency revisions. The packaged Lake configuration replaces
the companion Git resolution with a local path, and the Comparator files
are located under `comparators/`. A separate clean Cloud run tested this
packaged Lake configuration for the ordinary build and declaration checks.

## Clean Cloud build

On 10 December 2026, `bash scripts/verify.sh` exited 0 in a fresh checkout of
`930c66b8668553b5fa8c2ff0ef2f1c133d60d23c`. The host ran Linux 6.18.64 on
x86-64 using Lean 4.36.0-rc2 (commit
`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) and Mathlib at
`7bcc5e95ffc0d80d94adc6f17715f224d59d209b`. The run used cached artifacts
for the nine exact public dependency revisions in the lockfile. Lake compiled
all 247 Heat Flow modules and 186 bundled `OV` modules from source, including
the root `HeatFlow` module.

| Command | Outcome and scope |
| --- | --- |
| `python3 -B verification/check.py` | Passed the static inventory, source contract, import, dependency and challenge checks. |
| `lake build` | Exit 0, 9,183 jobs. |
| `lake env lean verification/Check.lean` | Exit 0. Checked the full recorded types of `HeatFlow.theorem11`, `HeatFlow.theorem12` and `HeatFlow.corollary13`, and printed their axiom dependencies. |
| `python3 -B verification/check.py --axiom-log <log>` | Exit 0. Each of the three declarations uses exactly `propext`, `Classical.choice` and `Quot.sound`. |

The clean run completed without a failed stage or retry. The
[build evidence](verification/evidence/clean-cloud-build.txt) records
selected output and exit statuses. Comparator, proof-export and standalone
kernel checks below are from earlier runs.

## Source checks and historical evidence

| Check | Outcome and scope |
| --- | --- |
| Source preservation | Compared 435 inherited Lean files to their fixed sources. 106 files contain comment-only edits. The text outside comments and executable token sequences agree in all 435 files. The relocated Comparator Lean files differ only in comments. The default Comparator configuration is byte-identical. |
| Dependency completeness | The production import graph reaches 186 included companion modules. All external package entries retain their exact Git revisions. A lightweight Lake configuration probe verified local copying into the sandbox-writable build tree. |
| Static package checks | The file inventory and hashes, Lean source ledger, import closure, declaration signatures, challenge-only holes, links and public-content checks passed. These are source and packaging checks. |
| Historical ordinary build | Exit 0, 9,183 jobs, under Lean 4.36.0-rc2. [Build excerpt](verification/evidence/historical-build.txt) |
| Historical Comparator | The default and paranoid sandboxed runs exited 0 for the three primary results. Lean's default kernel accepted the solution export. [Default verdict](verification/evidence/default-verdict.txt) · [Paranoid verdict](verification/evidence/paranoid-verdict.txt) |
| Historical kernel and axiom checks | Lean paranoid, `lean4lean`, `nanoda`, `con-leche` and `con-ron` accepted the historical solution export. The latter two reported modelling the `Lean.Syntax` inductive block in-process and checking its generated declarations. Each of the three solution closures uses exactly `propext`, `Classical.choice` and `Quot.sound`. The broader archived audit covers 1,709 axiom observations and four selected-module kernel replays. [Solution axioms](verification/evidence/axioms.txt) · [Archived audits and selected replays](verification/evidence/archived-audits-and-replays.txt) |

Two historical launcher attempts exited 1 before verification, first at the
runtime mount and then at export temporary storage. A private mount
namespace recovered the run with Bubblewrap enabled. A hosted dependency
preflight exited before any build or checker. An earlier umbrella replay
exited 139, separately from the successful selected-module and Comparator
checks. [Launcher outcomes](verification/evidence/launchers.txt)

The public evidence contains selected verdict lines, status counts and
summaries. It omits absolute paths, private repository identifiers,
transient launcher details and raw process output. SHA-256 digests identify
the retained originals. [Archival hashes](verification/evidence/archival-hashes.json) ·
[Source binding](verification/evidence/source-binding.json) ·
[Historical step statuses](verification/evidence/default-status.tsv)

[Reproduction commands](VERIFICATION.md)
