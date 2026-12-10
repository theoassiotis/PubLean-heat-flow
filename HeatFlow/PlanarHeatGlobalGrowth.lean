module

public import HeatFlow.EllipticActualCharpolyMoment
public import HeatFlow.EllipticEnsembleConcentration
public import HeatFlow.PlanarPolynomialEvaluationBound

/-! Exact finite centered covariance-heat polynomial norm, Eq. (41).
All Gaussian integrability is discharged for the actual matrix marginal. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators

namespace HeatFlow
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The literal centered scalar Gaussian norm of the covariance-heat characteristic polynomial. -/
def planarHeatCharpolyNormSq (N : Size) (c₀ c₁ : ℂ) (A : Mat N) : ℝ :=
  ∫ z : ℂ, ‖(covarianceHeat N c₀ c₁ A.charpoly).eval z‖ ^ 2
    ∂ellipticParticleReference N c₁

/-- Proposition 2.1 identifies the actual centered heat norm with its source norm pointwise. -/
theorem planarHeatCharpolyNormSq_eq_source (N : Size) (c₀ c₁ : ℂ)
    (hc₀ : ‖c₀‖ < 1) (hc₁ : ‖c₁‖ < 1) (A : Mat N) :
    planarHeatCharpolyNormSq N c₀ c₁ A =
      ∫ z : ℂ, ‖A.charpoly.eval z‖ ^ 2 ∂ellipticParticleReference N c₀ :=
  integral_ellipticScalarGaussian_heat_norm_sq N 1 c₀ c₁ hc₀ hc₁ A.charpoly

/-- The centered source integrand is actually product-integrable, using Eq. (35)'s finite sum. -/
theorem EllipticGaussian.integrable_centered_charpoly_norm_sq_prod
    {P : Measure Ω} {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1) :
    Integrable (fun p : Ω × ℂ => ‖(A p.1).charpoly.eval p.2‖ ^ 2)
      (P.prod (ellipticParticleReference N c)) := by
  let _ : IsProbabilityMeasure (P.map A) :=
    hA.map_eq_finiteEllipticGaussianLaw.symm ▸ finiteEllipticGaussianLaw_probability N 1 c
  let _ : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map hA.measurable.aemeasurable
  have hf := hA.measurable_charpoly_eval_norm_sq
  have hmean : Integrable (fun z => ∫ ω, ‖(A ω).charpoly.eval z‖ ^ 2 ∂P)
      (ellipticParticleReference N c) := by
    simp_rw [(hA.charpoly_secondMoment hc _).2]
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro k hk
    exact (integrable_planarPolynomial_norm_sq N c (heatHermite N c k)).div_const _
  apply (integrable_prod_iff' hf.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun z => (hA.charpoly_secondMoment hc z).1)
  · convert hmean using 1
    funext z
    apply integral_congr_ae
    filter_upwards with ω
    exact Real.norm_of_nonneg (sq_nonneg _)

/-- The finite source norm expectation equals the kernel rank times the top Hermite norm. -/
theorem EllipticGaussian.integral_centered_charpoly_norm_sq
    {P : Measure Ω} {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1) :
    (∫ ω, (∫ z : ℂ, ‖(A ω).charpoly.eval z‖ ^ 2 ∂ellipticParticleReference N c) ∂P) =
      ((N : ℝ) + 1) * ellipticHermiteNormSq N (N : ℕ) := by
  let _ : IsProbabilityMeasure (P.map A) :=
    hA.map_eq_finiteEllipticGaussianLaw.symm ▸ finiteEllipticGaussianLaw_probability N 1 c
  let _ : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map hA.measurable.aemeasurable
  have hprod := hA.integrable_centered_charpoly_norm_sq_prod hc
  rw [integral_integral_swap hprod]
  simp_rw [(hA.charpoly_secondMoment hc _).2]
  rw [integral_const_mul, integral_finsetSum]
  · simp only [integral_div, integral_ellipticParticleReference_heatHermite_norm_sq N c hc,
      div_self (ne_of_gt (ellipticHermiteNormSq_pos N _)), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  · intro k hk
    exact (integrable_planarPolynomial_norm_sq N c (heatHermite N c k)).div_const _

/-- Eq. (41): the random covariance-heat norm is intrinsically integrable. -/
theorem EllipticGaussian.integrable_planarHeatCharpolyNormSq
    {P : Measure Ω} {N : Size} {c₀ : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c₀ A) (hc₀ : ‖c₀‖ < 1) (c₁ : ℂ) (hc₁ : ‖c₁‖ < 1) :
    Integrable (fun ω => planarHeatCharpolyNormSq N c₀ c₁ (A ω)) P := by
  simp_rw [planarHeatCharpolyNormSq_eq_source N c₀ c₁ hc₀ hc₁]
  exact (hA.integrable_centered_charpoly_norm_sq_prod hc₀).integral_prod_left

/-- Exact finite expected heat norm in Eq. (41), for the actual Gaussian marginal. -/
theorem EllipticGaussian.integral_planarHeatCharpolyNormSq
    {P : Measure Ω} {N : Size} {c₀ : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c₀ A) (hc₀ : ‖c₀‖ < 1) (c₁ : ℂ) (hc₁ : ‖c₁‖ < 1) :
    (∫ ω, planarHeatCharpolyNormSq N c₀ c₁ (A ω) ∂P) =
      ((N : ℝ) + 1) * ellipticHermiteNormSq N (N : ℕ) := by
  simp_rw [planarHeatCharpolyNormSq_eq_source N c₀ c₁ hc₀ hc₁]
  exact hA.integral_centered_charpoly_norm_sq hc₀

end HeatFlow
