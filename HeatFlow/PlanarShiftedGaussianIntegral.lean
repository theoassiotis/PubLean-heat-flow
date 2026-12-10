module

public import HeatFlow.PlanarQuadraticCompletion
public import HeatFlow.MehlerGaussianIntegral

/-! Exact shifted scalar Gaussian integral in Eq. (33), using the actual
size-normalized Gaussian law and the checked quadratic completion. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OV.MatrixModel
open scoped ENNReal

namespace HeatFlow

/-- The actual Gaussian shift at the paper's size scale. -/
def planarShiftedGaussianLaw (N : Size) (v : ℝ) (c a : ℂ) : Measure ℂ :=
  (ellipticScalarGaussian (v / (N : ℕ)) (c / (N : ℕ))).map (fun w : ℂ => a + w)

instance planarShiftedGaussianLaw_probability (N : Size) (v : ℝ) (c a : ℂ) :
    IsProbabilityMeasure (planarShiftedGaussianLaw N v c a) := by
  unfold planarShiftedGaussianLaw
  infer_instance

/-- The exact normalized density of the shifted scalar law. -/
def planarShiftedGaussianDensity (N : Size) (v : ℝ) (c a z : ℂ) : ℝ :=
  (N : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c‖ ^ 2)) *
    Real.exp (-(N : ℝ) * ellipticScalarQuadratic v c a z)

theorem continuous_planarShiftedGaussianDensity (N : Size) (v : ℝ) (c a : ℂ) :
    Continuous (planarShiftedGaussianDensity N v c a) := by
  unfold planarShiftedGaussianDensity
  exact continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_ellipticScalarQuadratic v c a)))

theorem planarShiftedGaussianDensity_nonneg (N : Size) (v : ℝ) (c a z : ℂ) :
    0 ≤ planarShiftedGaussianDensity N v c a z := by
  unfold planarShiftedGaussianDensity
  positivity

/-- The Gaussian model has precisely the displayed shifted density. -/
theorem planarShiftedGaussianLaw_eq_withDensity (N : Size) (v : ℝ) (c a : ℂ)
    (hc : ‖c‖ < v) :
    planarShiftedGaussianLaw N v c a = volume.withDensity
      (fun z => ENNReal.ofReal (planarShiftedGaussianDensity N v c a z)) := by
  rw [planarShiftedGaussianLaw, ellipticScalarGaussian_translate_density_variance N v c a hc]
  congr 1
  funext z
  congr 1
  unfold planarShiftedGaussianDensity ellipticScalarQuadratic
  congr 2
  ring

theorem lintegral_planarShiftedGaussianDensity (N : Size) (v : ℝ) (c a : ℂ)
    (hc : ‖c‖ < v) :
    (∫⁻ z : ℂ, ENNReal.ofReal (planarShiftedGaussianDensity N v c a z)) = 1 := by
  have hm : planarShiftedGaussianLaw N v c a Set.univ = 1 := measure_univ
  rw [planarShiftedGaussianLaw_eq_withDensity N v c a hc,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hm
  exact hm

theorem integrable_planarShiftedGaussianDensity (N : Size) (v : ℝ) (c a : ℂ)
    (hc : ‖c‖ < v) : Integrable (planarShiftedGaussianDensity N v c a) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (continuous_planarShiftedGaussianDensity N v c a).aestronglyMeasurable
    (Filter.Eventually.of_forall (planarShiftedGaussianDensity_nonneg N v c a))).mp
  rw [lintegral_planarShiftedGaussianDensity N v c a hc]
  exact ENNReal.one_ne_top

theorem integral_planarShiftedGaussianDensity (N : Size) (v : ℝ) (c a : ℂ)
    (hc : ‖c‖ < v) : (∫ z : ℂ, planarShiftedGaussianDensity N v c a z) = 1 := by
  have hh := ofReal_integral_eq_lintegral_ofReal (integrable_planarShiftedGaussianDensity N v c a hc)
    (Filter.Eventually.of_forall (planarShiftedGaussianDensity_nonneg N v c a))
  rw [lintegral_planarShiftedGaussianDensity N v c a hc] at hh
  exact ENNReal.ofReal_eq_one.mp hh

/-- The density ratio behind Eq. (33), including the exact finite normalizing factor. -/
theorem planarShiftedGaussianDensity_exp_quadratic (N : Size) (v : ℝ) (c a z : ℂ)
    (hc : ‖c‖ < v) (hv : v < 1) :
    planarShiftedGaussianDensity N v c a z *
        Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c 0 z) =
      (Real.sqrt (1 - ‖c‖ ^ 2) / (1 - v) *
        Real.exp ((N : ℝ) * ‖a‖ ^ 2 / (1 - v))) *
      planarShiftedGaussianDensity N (planarDifferenceVariance v c)
        (planarDifferencePseudocovariance v c)
        (planarEllipseMap c a / ((1 - v : ℝ) : ℂ)) z := by
  have hδ : 0 < 1 - v := sub_pos.mpr hv
  have hd := ellipticScalar_discriminant_pos v c hc
  have hd1 : 0 < 1 - ‖c‖ ^ 2 := by
    simpa using ellipticScalar_discriminant_pos 1 c (hc.trans hv)
  have hsqrt : Real.sqrt (planarDifferenceVariance v c ^ 2 -
      ‖planarDifferencePseudocovariance v c‖ ^ 2) =
      Real.sqrt (v ^ 2 - ‖c‖ ^ 2) * Real.sqrt (1 - ‖c‖ ^ 2) / (1 - v) := by
    rw [planarDifference_discriminant v c hc hv, Real.sqrt_div (mul_nonneg hd.le hd1.le),
      Real.sqrt_mul hd.le, Real.sqrt_sq_eq_abs, abs_of_pos hδ]
  have hcomp := planarQuadraticCompletion v c a z hc hv
  rw [planarQuadraticDifference_eq v c _ hc hv] at hcomp
  have hshift : ellipticScalarQuadratic (planarDifferenceVariance v c)
      (planarDifferencePseudocovariance v c) 0
        (z - planarEllipseMap c a / ((1 - v : ℝ) : ℂ)) =
      ellipticScalarQuadratic (planarDifferenceVariance v c)
        (planarDifferencePseudocovariance v c)
        (planarEllipseMap c a / ((1 - v : ℝ) : ℂ)) z := by
    simp [ellipticScalarQuadratic]
  rw [hshift] at hcomp
  have he : -(N : ℝ) * ellipticScalarQuadratic v c a z +
      (N : ℝ) * ellipticScalarQuadratic 1 c 0 z =
      (N : ℝ) * ‖a‖ ^ 2 / (1 - v) +
        -(N : ℝ) * ellipticScalarQuadratic (planarDifferenceVariance v c)
          (planarDifferencePseudocovariance v c)
          (planarEllipseMap c a / ((1 - v : ℝ) : ℂ)) z := by
    calc
      _ = (N : ℝ) * (ellipticScalarQuadratic 1 c 0 z - ellipticScalarQuadratic v c a z) := by ring
      _ = _ := by rw [hcomp]; ring
  unfold planarShiftedGaussianDensity
  rw [mul_assoc, ← Real.exp_add, he, Real.exp_add, hsqrt]
  have hs0 : Real.sqrt (1 - ‖c‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd1).ne'
  field_simp

/-- Eq. (33) with genuine integrability against the actual shifted Gaussian law. -/
theorem planarShiftedGaussian_exp_quadratic (N : Size) (v : ℝ) (c a : ℂ)
    (hc : ‖c‖ < v) (hv : v < 1) :
    Integrable (fun z : ℂ => Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c 0 z))
      (planarShiftedGaussianLaw N v c a) ∧
    (∫ z : ℂ, Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c 0 z)
      ∂planarShiftedGaussianLaw N v c a) =
      Real.sqrt (1 - ‖c‖ ^ 2) / (1 - v) *
        Real.exp ((N : ℝ) * ‖a‖ ^ 2 / (1 - v)) := by
  let F := fun z : ℂ => Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c 0 z)
  let A := Real.sqrt (1 - ‖c‖ ^ 2) / (1 - v) *
    Real.exp ((N : ℝ) * ‖a‖ ^ 2 / (1 - v))
  let v' := planarDifferenceVariance v c
  let c' := planarDifferencePseudocovariance v c
  let a' := planarEllipseMap c a / ((1 - v : ℝ) : ℂ)
  have hadm : ‖c'‖ < v' := planarDifference_admissible v c hc hv
  have hpdf : Measurable (fun z : ℂ => ENNReal.ofReal (planarShiftedGaussianDensity N v c a z)) :=
    (continuous_planarShiftedGaussianDensity N v c a).measurable.ennreal_ofReal
  have hfinite : ∀ᵐ z : ℂ, ENNReal.ofReal (planarShiftedGaussianDensity N v c a z) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have he : (fun z : ℂ => (ENNReal.ofReal (planarShiftedGaussianDensity N v c a z)).toReal • F z) =
      fun z => A * planarShiftedGaussianDensity N v' c' a' z := by
    funext z
    rw [ENNReal.toReal_ofReal (planarShiftedGaussianDensity_nonneg N v c a z), smul_eq_mul]
    exact planarShiftedGaussianDensity_exp_quadratic N v c a z hc hv
  have hi : Integrable F (planarShiftedGaussianLaw N v c a) := by
    rw [planarShiftedGaussianLaw_eq_withDensity N v c a hc,
      integrable_withDensity_iff_integrable_smul' hpdf hfinite, he]
    exact (integrable_planarShiftedGaussianDensity N v' c' a' hadm).const_mul A
  have hint : (∫ z : ℂ, F z ∂planarShiftedGaussianLaw N v c a) = A := by
    rw [planarShiftedGaussianLaw_eq_withDensity N v c a hc,
      integral_withDensity_eq_integral_toReal_smul hpdf hfinite, he,
      integral_const_mul, integral_planarShiftedGaussianDensity N v' c' a' hadm, mul_one]
  exact ⟨hi, hint⟩

/-- Integrability in the source's shifted norm estimate. -/
theorem integrable_planarShiftedGaussian_exp_quadratic (N : Size) (v : ℝ) (c a : ℂ)
    (hc : ‖c‖ < v) (hv : v < 1) :
    Integrable (fun z : ℂ => Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c 0 z))
      (planarShiftedGaussianLaw N v c a) :=
  (planarShiftedGaussian_exp_quadratic N v c a hc hv).1

/-- The exact Gaussian shifted exponential integral, Eq. (33). -/
theorem integral_planarShiftedGaussian_exp_quadratic (N : Size) (v : ℝ) (c a : ℂ)
    (hc : ‖c‖ < v) (hv : v < 1) :
    (∫ z : ℂ, Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c 0 z)
      ∂planarShiftedGaussianLaw N v c a) =
      Real.sqrt (1 - ‖c‖ ^ 2) / (1 - v) *
        Real.exp ((N : ℝ) * ‖a‖ ^ 2 / (1 - v)) :=
  (planarShiftedGaussian_exp_quadratic N v c a hc hv).2

end HeatFlow
