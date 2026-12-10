# Verification

Run the static package checks with Python 3.11 or later from the package
root:

```sh
python3 -B verification/check.py
```

This checks the complete file inventory and SHA-256 hashes, the Lean source
ledger, the bundled import closure, the dependency locks, the exact
comparator signatures, and the placement of the three challenge
placeholders.

The full development checks use the pinned Lean toolchain:

```sh
bash scripts/verify.sh
bash scripts/verify-comparator.sh
bash scripts/verify-comparator.sh --independent
bash scripts/verify-comparator.sh --paranoid
```

`verify.sh` runs the ordinary build, checks full-type applications of the
three production theorems, and validates their printed axiom closures.
The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The Comparator runner requires Linux with Bubblewrap and working user
namespaces. The default comparison uses Lean's built-in verifier.
`--independent` adds the bundled `lean4lean` through
[comparators/lean4lean.json](comparators/lean4lean.json). `--paranoid` uses
the additional checkers bundled with this Lean release. The challenge
imports only `HeatFlow.Definitions`, and the matching solution imports the
three production proofs. The Comparator targets are outside the default
Lake build. The three challenge holes are scoped to the challenge.
[Comparator configuration](comparators/comparator.json)

[Completed checks and evidence](VERIFICATION_REPORT.md)
