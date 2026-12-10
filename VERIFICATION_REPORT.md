# Verification report

The static release checks apply to the source snapshot in
[verification/source.json](verification/source.json) for
arXiv:2608.05185v2. The archived runtime evidence applies to the recorded
statement types and their underlying production proof sources at the same
Lean and dependency revisions. The packaged Lake configuration replaces
the companion Git resolution with a local path, and the Comparator files
are located under `comparators/`. Runtime execution of this package
configuration is outside the archival evidence.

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

This report records historical runtime evidence and the static checks above.
It contains no fresh clean build, proof-export, kernel or Comparator verdict
for the packaged layout. [Reproduction commands](VERIFICATION.md)
