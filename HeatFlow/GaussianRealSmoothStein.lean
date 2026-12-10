module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace HeatFlow

private theorem gaussianPDFReal_standard (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

/-- The derivative of the pinned standard real Gaussian density. -/
theorem hasDerivAt_gaussianPDFReal_standard (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  rw [show gaussianPDFReal 0 1 = (fun y : ℝ =>
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) from
      funext gaussianPDFReal_standard]
  have he : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    convert (((hasDerivAt_id' x).pow 2).neg.div_const 2) using 1
    ring
  convert he.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹) using 1
  ring

private theorem integrable_mul_gaussianPDFReal_of_exp_bound (f : ℝ → ℝ)
    (hf : Measurable f) {C a : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, |f x| ≤ C * Real.exp (a * |x|)) :
    Integrable (fun x => f x * gaussianPDFReal 0 1 x) := by
  let K := C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (a ^ 2)
  have hg : Integrable (fun x : ℝ => K * Real.exp (-(1/4 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/4)).const_mul K
  apply hg.mono' (hf.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
  filter_upwards with x
  change ‖f x * gaussianPDFReal 0 1 x‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  refine (mul_le_mul_of_nonneg_right (h x) (gaussianPDFReal_nonneg _ _ _)).trans ?_
  have hbound : a * |x| - x ^ 2 / 2 ≤ a ^ 2 - x ^ 2 / 4 := by
    nlinarith [sq_nonneg (a - |x| / 2), sq_abs x]
  rw [gaussianPDFReal_standard]
  have hco : 0 ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  calc
    _ = (C * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (a * |x| - x ^ 2 / 2) := by
      rw [sub_eq_add_neg, Real.exp_add, ← neg_div]
      ring
    _ ≤ (C * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (a ^ 2 - x ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbound) hco
    _ = _ := by
      rw [show a ^ 2 - x ^ 2 / 4 = a ^ 2 + (-(1/4 : ℝ) * x ^ 2) by ring, Real.exp_add]
      dsimp [K]
      ring

/-- Exact one-dimensional Gaussian integration by parts under two-sided
exponential growth of the observable and its derivative. The two Gaussian
integrals are genuinely integrable. -/
theorem integral_gaussianReal_standard_smooth_stein
    (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hf'm : Measurable f')
    {C a : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |f x| ≤ C * Real.exp (a * |x|))
    (hb' : ∀ x, |f' x| ≤ C * Real.exp (a * |x|)) :
    Integrable f' (gaussianReal 0 1) ∧
    Integrable (fun x => x * f x) (gaussianReal 0 1) ∧
    (∫ x, f' x ∂gaussianReal 0 1) = ∫ x, x * f x ∂gaussianReal 0 1 := by
  let g := gaussianPDFReal 0 1
  have hfm : Measurable f := (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).measurable
  have hg0 : Integrable (fun x => f x * g x) :=
    integrable_mul_gaussianPDFReal_of_exp_bound f hfm hC hb
  have hg1 : Integrable (fun x => f' x * g x) :=
    integrable_mul_gaussianPDFReal_of_exp_bound f' hf'm hC hb'
  have hbx (x : ℝ) : |x * f x| ≤ C * Real.exp ((a + 1) * |x|) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)).trans ?_
    have hx : |x| ≤ Real.exp |x| := by
      linarith [Real.add_one_le_exp |x|]
    calc
      _ ≤ Real.exp |x| * (C * Real.exp (a * |x|)) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring
  have hgx : Integrable (fun x => x * f x * g x) :=
    integrable_mul_gaussianPDFReal_of_exp_bound _ (measurable_id.mul hfm) hC hbx
  have hf'γ : Integrable f' (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using hg1
  have hfxγ : Integrable (fun x => x * f x) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using hgx
  refine ⟨hf'γ, hfxγ, ?_⟩
  have hi0 : Integrable (fun x => g x * f x) := by
    simpa only [mul_comm] using hg0
  have hi1 : Integrable (fun x => g x * f' x) := by
    simpa only [mul_comm] using hg1
  have hi2 : Integrable (fun x => (-x * g x) * f x) := by
    convert hgx.neg using 1
    funext x
    change (-x * g x) * f x = -(x * f x * g x)
    ring
  have he := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := g) (v := f) (u' := fun x => -x * g x) (v' := f')
    (fun x _ => hasDerivAt_gaussianPDFReal_standard x) (fun x _ => hf x) hi1 hi2 hi0
  repeat rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  change (∫ x, g x * f' x) = ∫ x, g x * (x * f x)
  rw [he, ← integral_neg]
  congr 1
  funext x
  ring

end HeatFlow
