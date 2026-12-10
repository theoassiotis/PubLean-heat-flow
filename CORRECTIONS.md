# Corrections and differences from the paper

This document concerns [arXiv:2608.05185v2](https://arxiv.org/abs/2608.05185v2),
dated 17 September 2026. Page numbers refer to the printed PDF. The
comparison identifies no printed mathematical error in the hypotheses or
conclusions of Theorems 1.1 and 1.2 or Corollary 1.3. The entries below
describe representation choices, proof alternatives and differences in
auxiliary scope. [Paper-to-Lean correspondence](CORRESPONDENCE.md)

| ID | Paper location | Kind of difference |
| --- | --- | --- |
| D1 | §2.4, p. 10, (21) | Locally integrable logarithm at zero |
| D2 | Lemma 2.3 and §4.3, pp. 10, 16–17, (22), (43)–(45) | Direct local $L^1$ identification |
| D3 | Theorem 1.2, Eq. (11), p. 4, and Lemma 5.1, pp. 18–19 | Semicircle addition as a relation with a unique witness |
| D4 | Lemma 6.1, p. 20, (50) | Centered interval and eventual exponential bound |
| D5 | Corollary 1.3, p. 4 | Direct use of the interval criterion |

## D1. Represent the logarithm by a locally integrable function

The paper uses the logarithmic potential with value $-\infty$ at a zero
of a positive-degree polynomial. Lean uses a real-valued representative
with the totalized real logarithm. It agrees with the polynomial
logarithm away from the finite root set. This root set is Lebesgue-null,
so the locally integrable function, its disk integrals and its
distributional Laplacian are preserved.

**Lean implementation.** `polynomialLogPotential_eq_zeroMeasure_potential_ae`
and `polynomialLogDistribution_laplacian_eq_zeroMeasure` give the a.e.
and distributional identities.
[PolynomialLogPotential.lean](HeatFlow/PolynomialLogPotential.lean) ·
[LogKernelFundamental.lean](HeatFlow/LogKernelFundamental.lean)

**Effect.** The planar theorem uses the distributional identity and does
not need the pointwise extended-real formulation at a root. The general
planar identity for arbitrary compact finite positive measures is outside
the formalised scope.

## D2. Obtain the planar local limit directly

The paper uses subharmonic compactness and Hartogs' lemma to identify
subsequential limits from the shifted norms. The Lean proof uses the
shifted estimates to find near-contact points in interior disks. Disk
averages give a lower bound for the integral there, and the uniform upper
estimates turn it into a local $L^1$ bound. Pairing with test-function
Laplacians identifies the interior zero measure. The target probability
measure has full mass in the interior, yielding the weak limit.

**Lean implementation.** `tendsto_planarLogPotential_localL1_of_shifted_rates`
and `weakly_zeroMeasure_elliptic_of_localL1` supply the local convergence
and weak-limit steps.
[PlanarLogPotentialLimit.lean](HeatFlow/PlanarLogPotentialLimit.lean) ·
[PlanarLocalL1ZeroLimit.lean](HeatFlow/PlanarLocalL1ZeroLimit.lean)

**Effect.** The conclusion of Proposition 4.1 and its use in Theorem 1.1
are preserved. The general Hartogs lemma and the whole-plane
subsequence formulation in (43)–(44) are outside the formalised scope.

## D3. Specify the boundary law by a unique witness

The paper denotes its real limiting law by free convolution with a
semicircle. The Lean theorem asserts existence of a unique compactly
supported real probability measure satisfying the explicit local
$R$-transform addition equation. The input $R$-transform adds $sw$, which
is the $R$-transform of the variance-$s$ semicircle. The probability
witness is deterministic, and the affine image of that same witness
appears in both convergence statements.

**Lean implementation.** `SemicircleAddition` specifies the equation.
`deformedGUESemicircleLaw` constructs the witness from the mean resolvent
law and concentration, and `SemicircleAddition.probability_unique` gives
uniqueness.
[Definitions.lean](HeatFlow/Definitions.lean) ·
[Theorem12.lean](HeatFlow/Theorem12.lean) ·
[RTransformUniqueness.lean](HeatFlow/RTransformUniqueness.lean)

**Effect.** Theorem 1.2 specifies the same limiting measure. General free
addition of two arbitrary compactly supported probabilities lies outside
the formalised scope.

## D4. Use a centered interval with the required exponential estimate

Lemma 6.1 allows an arbitrary nondegenerate real interval and formulates its
hypothesis using the logarithmic limsup of the weighted squared norm.
The exported Lean criterion uses a centered interval with an eventual
exponential estimate. Translating the polynomial, measure and arcsine
weight shifts the interval without changing the weighted integral. The
exponential estimate for every positive rate follows from the logarithmic
limsup bound with a smaller rate, since
$(n+1)/n\to1$ for the zero-based index. The formal proof controls zeros
off the interval through projected logarithmic tests.

**Lean implementation.** `weightedZeroConvergenceCriterion_complexArcsine`
gives the centered statement. The boundary proof uses a centered interval
that contains the compact limiting support.
[WeightedIntervalZeroConvergence.lean](HeatFlow/WeightedIntervalZeroConvergence.lean) ·
[BoundaryDeformedGUE.lean](HeatFlow/BoundaryDeformedGUE.lean)

**Effect.** A centered enclosing interval suffices for Theorem 1.2 and
Corollary 1.3. No bound on the roots is imposed, and the general
translated statement is not a separate exported library declaration.

## D5. Prove the Ginibre limit using the interval criterion

The Ginibre case is the zero-source boundary specialization. The Lean
proof combines a finite weighted characteristic-polynomial bound with the
interval criterion applied to the variance-one semicircle on $[-2,2]$.
The target measure has continuous logarithmic potential and the required
support by the semicircle lemmas.

**Lean implementation.** `corollary13` uses
`Conditional.corollary13_of_interval_weighted_zero_criterion`.
[Corollary13.lean](HeatFlow/Corollary13.lean) ·
[GinibreBoundaryKernel.lean](HeatFlow/GinibreBoundaryKernel.lean)

**Effect.** The almost-sure convergence and the range of couplings in
Corollary 1.3 are unchanged.
