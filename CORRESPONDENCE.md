# Paper-to-Lean correspondence

The source is [arXiv:2608.05185v2](https://arxiv.org/abs/2608.05185v2),
dated 17 September 2026. Page numbers refer to the printed PDF.
[CORRECTIONS.md](CORRECTIONS.md) records differences in proof,
representation and scope.

## Principal results

| Paper result | Lean declaration | Mathematical content |
| --- | --- | --- |
| Theorem 1.1, pp. 2–3, (6)–(7) | [HeatFlow.theorem11](HeatFlow/Theorem11.lean) | The source and perturbation variances add, as do the covariance parameters. Both the heated zero measures and target eigenvalue measures converge to the same translated uniform ellipse law. |
| Theorem 1.2, p. 4, (11) | [HeatFlow.theorem12](HeatFlow/Theorem12.lean) | A deterministic Hermitian source with uniformly bounded operator norm and a weak empirical limit is perturbed by two Gaussian marginals. At boundary covariance $su^2$, both weak limits are the same affine image of a unique compactly supported real probability measure given by semicircle addition. |
| Corollary 1.3, p. 4 | [HeatFlow.corollary13](HeatFlow/Corollary13.lean) | Heating the complex Ginibre characteristic polynomial with coefficient $-1/(2N)$ in front of the second derivative gives the variance-one semicircle as the almost-sure weak limit of the complex zero measures. |

The exact proposition bodies are `HeatFlow.Draft.theorem11Target`,
`HeatFlow.Draft.theorem12Target` and `HeatFlow.Draft.corollary13Target`.
The three Comparator statements spell out these bodies as
`HeatFlowComparator.theorem11`, `HeatFlowComparator.theorem12` and
`HeatFlowComparator.corollary13`. The principal declarations carry the
hypotheses below. Auxiliary reductions with explicit analytic premises
are separate declarations. [Proposition bodies](HeatFlow/Statements.lean) ·
[Comparator challenge](comparators/Verification/Comparator/Challenge.lean)

**Theorem 1.1.** The perturbation variance $s$ is positive, the source
variance $s_0$ is nonnegative, the source covariance satisfies
$\lvert d\rvert\leq s_0$, and the two perturbation covariances satisfy
$\lvert\kappa_j\rvert\leq s$. Both total covariances satisfy
$\lvert d+\kappa_j\rvert<s_0+s$. The whole source family is independent
of the pair of whole perturbation families. The scalar translations are
deterministic and converge. The assertion applies to every coupling
satisfying these conditions.

**Theorem 1.2.** The perturbation variance $s$ is positive, $\lvert u\rvert=1$,
and $\lvert c_0\rvert\leq s$. The deterministic Hermitian source has a
uniform Euclidean operator norm bound, with an empirical eigenvalue law
converging to the complex embedding of a real probability measure. The
scalar translations are deterministic and converge. The two Gaussian
marginals, at $c_0$ and $su^2$, can be coupled arbitrarily. The theorem
constructs the unique deterministic semicircle-addition measure before
quantifying over the probability-one event, and applies the same affine map
$x\mapsto b+ux$ to the limits of both sequences.

**Corollary 1.3.** At each positive size the entries are independent complex
Gaussians whose real and imaginary parts are jointly Gaussian, with mean
zero, variance $1/N$ and pseudocovariance zero. Coupling between sizes is
arbitrary. The limit concerns all complex roots with multiplicity. The
real semicircle is embedded into $\mathbb C$.

## Conventions

- `Size` is the type of positive natural numbers. The coefficient of
  the $2k$-th derivative in `heat` is $(t/(2N))^k/k!$. The finite sum
  includes $k=\lfloor\deg(p)/2\rfloor$, and `covarianceHeat` sets
  $t=c_0-c_1$.
- `EllipticGaussian` specifies a measurable matrix with a jointly real
  Gaussian law. For entries $X_{ij}$ and $X_{kl}$, the expectation with
  the second factor conjugated has coefficient $s/N$ and Kronecker
  factors $\delta_{ik}\delta_{jl}$. The expectation without
  conjugation has coefficient $c/N$ and factors $\delta_{il}\delta_{jk}$.
- `zeroMeasure` gives weight $1/N$ to each occurrence of a root in the
  multiset. `eigenvalueMeasure` uses the characteristic polynomial.
  `Weakly` tests every bounded continuous real function. In the two
  theorems, the conjunction of both convergences and the quantification
  over test functions are inside one almost-sure event.
- `ellipse` is the image of the closed unit disk under
  $w\mapsto\sqrt S\,w+(c/\sqrt S)\overline w$. For $\lvert c\rvert<S$,
  `ellipticMeasure` has planar Lebesgue density
  $S/[\pi(S^2-\lvert c\rvert^2)]$ on that ellipse.
- `SemicircleAddition` specifies compact supports and addition of the
  analytic $R$-transform germs near zero. The Cauchy transform convention
  is $G_\mu(z)=\int(z-x)^{-1}\,d\mu(x)$ and the semicircle transform
  adds $sw$. The boundary theorem asserts existence and uniqueness of the
  real probability measure with these properties.

See [Definitions.lean](HeatFlow/Definitions.lean) for these conventions.

## Supporting results and scope

Declaration names in this table are relative to the `HeatFlow` namespace.

| Paper result | Lean declarations | Coverage |
| --- | --- | --- |
| Proposition 2.1, p. 9, (19) | `integral_elliptic_density_covarianceHeat_norm_sq` | Scalar norm transfer for arbitrary shifts and polynomials and both strict covariance bounds. |
| Proposition 2.2, p. 10, (20) | `EllipticGaussian.integral_covarianceHeat_charpoly_norm_sq_eq` | Matrix second-moment transfer, including degenerate covariance endpoints. |
| Lemma 2.3, p. 10, (22) | `tendsto_planarLogPotential_localL1_of_shifted_rates` | The planar application has a separate local $L^1$ proof. The general subharmonic compactness and Hartogs statement is outside the formalised scope. |
| Lemma 3.1, p. 11, (24)–(25) | `EllipticGaussian.exists_eigenvalueLaw_uniformPermutation_prod`, `ellipticProjectionKernel_eq_sum`, `integral_ellipticProjectionKernel_mul`, `ellipticEnsembleCorrelation_eq_det_kernel` | Exact labelled eigenvalue law, kernel and finite correlations. Kernel reproduction is proved. The identification of the weighted $L^2$ projection range is implicit in the finite basis identities. |
| Lemma 3.2, p. 11, (26) | `hasSum_heatHermite_mehler`, `sum_heatHermite_diagonal_le_mehler` | Mehler series and finite bound. The classical physicists’ Hermite identification is outside the formalised scope. |
| Lemma 3.3, p. 12, (27) | `ae_elliptic_eigenvalueMeasure_weakly`, `ellipticGaussian_test_abs_tail_exists_rate` | Almost-sure weak limit for arbitrary couplings with the prescribed marginals. |
| Lemma 3.4, p. 12, (28)–(29) | `continuous_unit_ellipticLogPotential`, `ellipticLogPotential_one_eq_quadratic` | Global continuity and the quadratic formula on the closed ellipse. |
| Proposition 4.1, pp. 13, 17, (30), (45) | `ae_planar_covarianceHeat_zeroMeasure_weakly` | Almost-sure weak zero limit for the normalized planar source. |
| Lemma 4.2, pp. 13–14, (35)–(37) | `EllipticGaussian.charpoly_secondMoment`, `EllipticGaussian.charpoly_secondMoment_le_mehler`, `norm_sq_polynomial_eval_le_planarGaussian_of_natDegree_le` | Exact moment and uniform bounds, with the finite sum through degree $N$. |
| Proposition 4.3, pp. 14–15, (38) | `ae_forall_tendsto_planarShiftedNorm_log`, `ae_elliptic_eigenvalueMeasure_weakly` | The shifted-norm theorem uses the initial weak-law event. The second declaration supplies that event from the same Gaussian marginals. |
| Lemma 5.1, pp. 18–19 | `exists_deformedGUE_law_and_wassersteinOne`, `deformedGUESemicircleLaw`, `SemicircleAddition.probability_unique` | Almost-sure spectral law, mean $W_1$ limit, density bound and continuous potential for the compact real limit. |
| Lemma 5.2, p. 19, (48) | `exists_semicircleAddition_eventually_log_integral_det_sq_le_globally` | The eventual bound holds uniformly for all complex evaluation points, implying the stated compact-interval bound. |
| Lemma 6.1, p. 20, (50) | `weightedZeroConvergenceCriterion_complexArcsine` | The exported criterion uses a centered nondegenerate interval. Translation recovers the arbitrary-center application. |
| Proposition 6.2, p. 21 | `exists_semicircleAddition_ae_weakly_boundaryHeat_zeroMeasure` | Boundary zero limit for the normalized Hermitian source, with the actual Gaussian marginals. |

The formalisation does not include the general two-input free-convolution
construction, the general planar distribution identity for arbitrary
compactly supported finite positive measures, or all ancillary claims about
classical special functions and weighted potential theory. The numerical
illustrations in §7, the simple-root velocity formula and the support
classification for the two-point source are outside its formalised scope.
The results do not assert the full Hall–Ho conjecture for arbitrary source
ensembles.
