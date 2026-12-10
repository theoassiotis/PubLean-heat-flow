# The heat flow conjecture for random matrices

A Lean formalisation of Theorems 1.1 and 1.2 and Corollary 1.3 of
[On the heat flow conjecture for random matrices, arXiv:2608.05185v2](https://arxiv.org/abs/2608.05185v2).

The results compare the zeros obtained by heating a random characteristic
polynomial with the eigenvalues obtained by changing the Gaussian matrix
covariance. Both empirical measures count multiplicities and have mass one.

| Paper result | Setting | Limit |
| --- | --- | --- |
| Theorem 1.1 | Elliptic Gaussian sources with a deterministic scalar translation and strictly interior total covariances | A translated uniform ellipse law |
| Theorem 1.2 | Uniformly operator-bounded deterministic Hermitian sources and a boundary Gaussian covariance | An affine image of the free addition of the source limit and a semicircle law |
| Corollary 1.3 | Complex Ginibre characteristic polynomials at heat parameter $-1$ | The variance-one semicircle in $\mathbb C$ |

Both convergences in each theorem hold on the same probability-one event.
The hypotheses of Theorem 1.1 require independence of the source family from
the paired perturbation families. Theorem 1.2 and Corollary 1.3 allow
arbitrary couplings across matrix sizes.

## Main declarations

- `HeatFlow.theorem11`, the interior elliptic limit.
- `HeatFlow.theorem12`, the boundary limit and its unique deterministic
  semicircle-addition measure.
- `HeatFlow.corollary13`, the Ginibre specialization.

The root module is `HeatFlow`. The definitions and exact proposition bodies
are in [Definitions.lean](HeatFlow/Definitions.lean) and
[Statements.lean](HeatFlow/Statements.lean).
[CORRESPONDENCE.md](CORRESPONDENCE.md) maps the paper to Lean declarations.
[CORRECTIONS.md](CORRECTIONS.md) describes differences in representation,
proof and scope.

## Build

Install [Lean using elan](https://github.com/leanprover/elan) and run:

```sh
lake build
```

The toolchain is selected by `lean-toolchain`, and `lake-manifest.json` fixes
the public dependencies. The required `OV` source is included under
`vendor/ov` as a local Lake dependency. [DEPENDENCIES.md](DEPENDENCIES.md)

## Verify

The source inventory and hash checks run with Python 3.11 or later:

```sh
python3 -B verification/check.py
```

The full build and declaration checks and the separate Linux Comparator
check are available through the following commands. Comparator requires
Bubblewrap with working user namespaces.

```sh
bash scripts/verify.sh
bash scripts/verify-comparator.sh
```

The Comparator challenges cover the three principal results. Their
intentional proof placeholders are outside the default build. The matching
solution file contains the proofs. See the
[verification instructions](VERIFICATION.md) and the
[verification report](VERIFICATION_REPORT.md).

## Licence

This project is licensed under the [Apache License 2.0](LICENSE).
Included source retains applicable licences and notices.
[Third-party notices](THIRD_PARTY_NOTICES.md)

[Citation](CITATION.cff) · [Mathematical references](REFERENCES.md)
