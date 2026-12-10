module

public import HeatFlow.FiniteGaussianDirectionalStein

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace HeatFlow

private theorem integrable_stdGaussian_bounded_directional_derivative
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} {D : E → E →L[ℝ] ℂ}
    (hd : ∀ x, HasFDerivAt f (D x) x) {C : ℝ} (hD : ∀ x, ‖D x‖ ≤ C) (v : E) :
    Integrable (fun x => D x v) (stdGaussian E) := by
  simp_rw [← fun x => (hd x).fderiv]
  refine (integrable_const (C * ‖v‖)).mono'
    (((ContinuousLinearMap.measurable_apply v).comp (measurable_fderiv ℝ f)).aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (by simpa only [(hd x).fderiv] using hD x) (norm_nonneg _))

private theorem integrable_inner_mul_stdGaussian_bounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} (hCont : Continuous f) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C) (v : E) :
    Integrable (fun x => (⟪v, x⟫_ℝ : ℂ) * f x) (stdGaussian E) := by
  refine ((integrable_exp_mul_norm_stdGaussian 1 (E := E)).const_mul (C * ‖v‖)).mono'
    (((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
      hCont).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (‖v‖ * ‖x‖) * C :=
      mul_le_mul (abs_real_inner_le_norm _ _) (hf x) (norm_nonneg _) (by positivity)
    _ = (C * ‖v‖) * ‖x‖ := by ring
    _ ≤ (C * ‖v‖) * Real.exp (1 * ‖x‖) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ‖x‖]) (by positivity)

/-- Directional Gaussian integration by parts for a complex observable whose
value and real derivative are uniformly bounded. -/
theorem integral_fderiv_apply_stdGaussian_complex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℂ) (D : E → E →L[ℝ] ℂ)
    (hd : ∀ x, HasFDerivAt f (D x) x) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖D x‖ ≤ C) (v : E) :
    (∫ x, D x v ∂stdGaussian E) = ∫ x, (⟪v, x⟫_ℝ : ℂ) * f x ∂stdGaussian E := by
  have hdRe (x : E) : HasFDerivAt (fun y => (f y).re) (Complex.reCLM.comp (D x)) x :=
    Complex.reCLM.hasFDerivAt.comp x (hd x)
  have hdIm (x : E) : HasFDerivAt (fun y => (f y).im) (Complex.imCLM.comp (D x)) x :=
    Complex.imCLM.hasFDerivAt.comp x (hd x)
  have hDiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hRe := integral_fderiv_apply_stdGaussian_of_exponential_growth
    (fun x => (f x).re) (fun x => (hdRe x).differentiableAt) C 0 hC le_rfl
    (fun x => by simpa using (Complex.abs_re_le_norm (f x)).trans (hf x))
    (fun x => by
      rw [(hdRe x).fderiv]
      simp only [zero_mul, Real.exp_zero, mul_one]
      apply ContinuousLinearMap.opNorm_le_bound _ hC
      intro w
      exact (Complex.abs_re_le_norm (D x w)).trans <|
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))) v
  have hIm := integral_fderiv_apply_stdGaussian_of_exponential_growth
    (fun x => (f x).im) (fun x => (hdIm x).differentiableAt) C 0 hC le_rfl
    (fun x => by simpa using (Complex.abs_im_le_norm (f x)).trans (hf x))
    (fun x => by
      rw [(hdIm x).fderiv]
      simp only [zero_mul, Real.exp_zero, mul_one]
      apply ContinuousLinearMap.opNorm_le_bound _ hC
      intro w
      exact (Complex.abs_im_le_norm (D x w)).trans <|
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))) v
  have hDeriv := integrable_stdGaussian_bounded_directional_derivative hd hD v
  have hInner := integrable_inner_mul_stdGaussian_bounded hDiff.continuous hC hf v
  apply Complex.ext
  · have hl : (∫ x, D x v ∂stdGaussian E).re = ∫ x, (D x v).re ∂stdGaussian E :=
      (integral_re hDeriv).symm
    have hr : (∫ x, (⟪v, x⟫_ℝ : ℂ) * f x ∂stdGaussian E).re =
        ∫ x, ((⟪v, x⟫_ℝ : ℂ) * f x).re ∂stdGaussian E := (integral_re hInner).symm
    rw [hl, hr]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simpa only [(hdRe _).fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply] using hRe
  · have hl : (∫ x, D x v ∂stdGaussian E).im = ∫ x, (D x v).im ∂stdGaussian E :=
      (integral_im hDeriv).symm
    have hr : (∫ x, (⟪v, x⟫_ℝ : ℂ) * f x ∂stdGaussian E).im =
        ∫ x, ((⟪v, x⟫_ℝ : ℂ) * f x).im ∂stdGaussian E := (integral_im hInner).symm
    rw [hl, hr]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    simpa only [(hdIm _).fderiv, ContinuousLinearMap.comp_apply, Complex.imCLM_apply] using hIm

/-- Combine the real and imaginary Stein directions that generate a
complex entry of a real-linear Gaussian matrix map. -/
theorem integral_linearCombination_fderiv_apply_stdGaussian_complex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℂ) (D : E → E →L[ℝ] ℂ)
    (hd : ∀ x, HasFDerivAt f (D x) x) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖D x‖ ≤ C) (u v : E) (a : ℂ) :
    (∫ x, D x u + a * D x v ∂stdGaussian E) =
      ∫ x, ((⟪u, x⟫_ℝ : ℂ) + a * ⟪v, x⟫_ℝ) * f x ∂stdGaussian E := by
  have hDInt := integrable_stdGaussian_bounded_directional_derivative hd hD
  have hCont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hInt := integrable_inner_mul_stdGaussian_bounded hCont hC hf
  have hp := integral_fderiv_apply_stdGaussian_complex f D hd C hC hf hD
  rw [integral_add (hDInt u) ((hDInt v).const_mul a), integral_const_mul, hp u, hp v]
  simp_rw [add_mul, mul_assoc a]
  rw [integral_add (hInt u) ((hInt v).const_mul a), integral_const_mul]

end HeatFlow
