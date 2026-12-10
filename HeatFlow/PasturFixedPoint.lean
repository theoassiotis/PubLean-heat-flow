module

public import HeatFlow.RealResolventTests
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

namespace HeatFlow

private theorem sub_ofReal_ne_zero_of_im_pos (w : ℂ) (hw : 0 < w.im) (x : ℝ) :
    w - (x : ℂ) ≠ 0 :=
  norm_pos_iff.mp (hw.trans_le (im_le_norm_sub_ofReal w hw x))

theorem integrable_inv_sub_ofReal (μ : Measure ℝ) [IsFiniteMeasure μ]
    (w : ℂ) (hw : 0 < w.im) : Integrable (fun x : ℝ => (w - (x : ℂ))⁻¹) μ :=
  (realResolventTest w hw).integrable (μ := μ)

theorem integrable_norm_inv_sub_ofReal_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (w : ℂ) (hw : 0 < w.im) : Integrable (fun x : ℝ => ‖(w - (x : ℂ))⁻¹‖ ^ 2) μ := by
  have hm : Continuous (fun x : ℝ => ‖(w - (x : ℂ))⁻¹‖ ^ 2) :=
    (lipschitzWith_inv_sub_ofReal w hw).continuous.norm.pow 2
  apply (integrable_const (w.im⁻¹ ^ 2)).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inv_sub_ofReal_le w hw x) 2

private theorem neg_im_inv_sub_ofReal (w : ℂ) (x : ℝ) :
    -((w - (x : ℂ))⁻¹).im = w.im * ‖(w - (x : ℂ))⁻¹‖ ^ 2 := by
  rw [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, sub_zero, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_inv, neg_div, neg_neg, div_eq_mul_inv]

/-- The exact upper-half-plane Cauchy-transform imaginary-part identity. -/
theorem neg_im_cauchyTransform_eq_mul_integral_norm_inv_sub_ofReal_sq
    (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℂ) (hw : 0 < w.im) :
    -(cauchyTransform μ w).im = w.im * ∫ x : ℝ, ‖(w - (x : ℂ))⁻¹‖ ^ 2 ∂μ := by
  have hi := Complex.imCLM.integral_comp_comm (integrable_inv_sub_ofReal μ w hw)
  change (∫ x : ℝ, ((w - (x : ℂ))⁻¹).im ∂μ) = (cauchyTransform μ w).im at hi
  rw [← hi, ← integral_neg]
  simp_rw [neg_im_inv_sub_ofReal, integral_const_mul]

/-- The actual Cauchy transform of a probability maps the open upper half-plane
into the open lower half-plane. -/
theorem im_cauchyTransform_neg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w : ℂ) (hw : 0 < w.im) : (cauchyTransform μ w).im < 0 := by
  have hp : 0 < ∫ x : ℝ, ‖(w - (x : ℂ))⁻¹‖ ^ 2 ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
      (integrable_norm_inv_sub_ofReal_sq μ w hw)).mpr
    have he : Function.support (fun x : ℝ => ‖(w - (x : ℂ))⁻¹‖ ^ 2) = univ :=
      Set.eq_univ_of_forall fun x => pow_ne_zero _ (norm_ne_zero_iff.mpr
        (inv_ne_zero (sub_ofReal_ne_zero_of_im_pos w hw x)))
    rw [he]
    simp
  rw [← neg_pos]
  rw [neg_im_cauchyTransform_eq_mul_integral_norm_inv_sub_ofReal_sq μ w hw]
  exact mul_pos hw hp

/-- A Jensen estimate for the actual real-law Cauchy integral. -/
theorem norm_cauchyTransform_sq_le_integral_norm_inv_sub_ofReal_sq
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : ℂ) (hw : 0 < w.im) :
    ‖cauchyTransform μ w‖ ^ 2 ≤ ∫ x : ℝ, ‖(w - (x : ℂ))⁻¹‖ ^ 2 ∂μ := by
  let f : ℝ → ℂ := fun x => (w - (x : ℂ))⁻¹
  have hj : (∫ x : ℝ, ‖f x‖ ∂μ) ^ 2 ≤ ∫ x : ℝ, ‖f x‖ ^ 2 ∂μ :=
    (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all _ fun _ => norm_nonneg _) (integrable_inv_sub_ofReal μ w hw).norm
      (integrable_norm_inv_sub_ofReal_sq μ w hw)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans hj

theorem integrable_inv_sub_ofReal_mul (μ : Measure ℝ) [IsFiniteMeasure μ]
    (u w : ℂ) (hu : 0 < u.im) (hw : 0 < w.im) :
    Integrable (fun x : ℝ => (u - (x : ℂ))⁻¹ * (w - (x : ℂ))⁻¹) μ :=
  (integrable_inv_sub_ofReal μ u hu).mul_bdd
    (integrable_inv_sub_ofReal μ w hw).aestronglyMeasurable
    (ae_of_all _ (norm_inv_sub_ofReal_le w hw))

/-- Exact two-parameter resolvent identity after integration. -/
theorem cauchyTransform_sub_eq_mul_integral_inv_sub_ofReal_mul
    (μ : Measure ℝ) [IsFiniteMeasure μ] (u w : ℂ) (hu : 0 < u.im) (hw : 0 < w.im) :
    cauchyTransform μ u - cauchyTransform μ w =
      (w - u) * ∫ x : ℝ, (u - (x : ℂ))⁻¹ * (w - (x : ℂ))⁻¹ ∂μ := by
  unfold cauchyTransform
  rw [← integral_sub (integrable_inv_sub_ofReal μ u hu) (integrable_inv_sub_ofReal μ w hw),
    ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    field_simp [sub_ofReal_ne_zero_of_im_pos u hu x, sub_ofReal_ne_zero_of_im_pos w hw x]
    ring

/-- The Cauchy transform is uniformly Lipschitz in the spectral parameter when
both imaginary parts are bounded below. -/
theorem norm_cauchyTransform_sub_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (u w : ℂ) (hu : 0 < u.im) (hw : 0 < w.im) :
    ‖cauchyTransform μ u - cauchyTransform μ w‖ ≤ ‖u - w‖ * (u.im⁻¹ * w.im⁻¹) := by
  rw [cauchyTransform_sub_eq_mul_integral_inv_sub_ofReal_mul μ u w hu hw,
    norm_mul, norm_sub_rev w u]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∫ x : ℝ, ‖(u - (x : ℂ))⁻¹ * (w - (x : ℂ))⁻¹‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, u.im⁻¹ * w.im⁻¹ ∂μ := by
      apply integral_mono (integrable_inv_sub_ofReal_mul μ u w hu hw).norm (integrable_const _)
      intro x
      change ‖(u - (x : ℂ))⁻¹ * (w - (x : ℂ))⁻¹‖ ≤ u.im⁻¹ * w.im⁻¹
      rw [norm_mul]
      exact mul_le_mul (norm_inv_sub_ofReal_le u hu x) (norm_inv_sub_ofReal_le w hw x)
        (norm_nonneg _) (inv_nonneg.mpr hu.le)
    _ = _ := by simp

/-- The shifted argument in the scalar Pastur equation remains in the open
upper half-plane for every closed lower half-plane candidate. -/
theorem pastur_shift_im_pos (s : ℝ) (hs : 0 ≤ s) {z m : ℂ} (hz : 0 < z.im)
    (hm : m.im ≤ 0) : 0 < (z - (s : ℂ) * m).im := by
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  linarith [mul_nonpos_of_nonneg_of_nonpos hs hm]

/-- The imaginary-part identity forces a strict (L^2) contraction at any
lower-half-plane fixed point, with the positive variance parameter (s). -/
theorem mul_integral_norm_inv_sub_ofReal_sq_lt_one_of_pastur_fixedPoint
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) (hs : 0 < s) (z m : ℂ)
    (hz : 0 < z.im) (hm : m.im ≤ 0)
    (hfix : m = cauchyTransform μ (z - (s : ℂ) * m)) :
    s * (∫ x : ℝ, ‖(z - (s : ℂ) * m - (x : ℂ))⁻¹‖ ^ 2 ∂μ) < 1 := by
  let w := z - (s : ℂ) * m
  have hw : 0 < w.im := pastur_shift_im_pos s hs.le hz hm
  have hwi : w.im = z.im - s * m.im := by
    simp [w, Complex.sub_im, Complex.mul_im]
  have he := neg_im_cauchyTransform_eq_mul_integral_norm_inv_sub_ofReal_sq μ w hw
  change m = cauchyTransform μ w at hfix
  rw [← hfix] at he
  have hi : (∫ x : ℝ, ‖(w - (x : ℂ))⁻¹‖ ^ 2 ∂μ) = -m.im / w.im :=
    (eq_div_iff hw.ne').mpr (by simpa only [mul_comm] using he.symm)
  change s * (∫ x : ℝ, ‖(w - (x : ℂ))⁻¹‖ ^ 2 ∂μ) < 1
  rw [hi, ← mul_div_assoc, div_lt_iff₀ hw, one_mul, hwi]
  linarith

/-- Uniqueness of the scalar Pastur fixed point in the closed lower half-plane
for every upper-half-plane spectral parameter. -/
theorem pastur_fixedPoint_unique (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℝ) (hs : 0 < s) (z m₁ m₂ : ℂ) (hz : 0 < z.im)
    (h₁ : m₁.im ≤ 0) (h₂ : m₂.im ≤ 0)
    (hf₁ : m₁ = cauchyTransform μ (z - (s : ℂ) * m₁))
    (hf₂ : m₂ = cauchyTransform μ (z - (s : ℂ) * m₂)) : m₁ = m₂ := by
  let u := z - (s : ℂ) * m₁
  let w := z - (s : ℂ) * m₂
  have hu : 0 < u.im := pastur_shift_im_pos s hs.le hz h₁
  have hw : 0 < w.im := pastur_shift_im_pos s hs.le hz h₂
  let f : ℝ → ℂ := fun x => (u - (x : ℂ))⁻¹
  let g : ℝ → ℂ := fun x => (w - (x : ℂ))⁻¹
  let J : ℂ := ∫ x, f x * g x ∂μ
  let I₁ := ∫ x, ‖f x‖ ^ 2 ∂μ
  let I₂ := ∫ x, ‖g x‖ ^ 2 ∂μ
  have hI₁ : s * I₁ < 1 :=
    mul_integral_norm_inv_sub_ofReal_sq_lt_one_of_pastur_fixedPoint μ s hs z m₁ hz h₁ hf₁
  have hI₂ : s * I₂ < 1 :=
    mul_integral_norm_inv_sub_ofReal_sq_lt_one_of_pastur_fixedPoint μ s hs z m₂ hz h₂ hf₂
  have hJ : ‖J‖ ≤ (I₁ + I₂) / 2 := by
    have hf : Integrable (fun x => ‖f x‖ ^ 2) μ := integrable_norm_inv_sub_ofReal_sq μ u hu
    have hg : Integrable (fun x => ‖g x‖ ^ 2) μ := integrable_norm_inv_sub_ofReal_sq μ w hw
    calc
      _ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2 ∂μ := by
        apply integral_mono (integrable_inv_sub_ofReal_mul μ u w hu hw).norm ((hf.add hg).div_const _)
        intro x
        change ‖f x * g x‖ ≤ (‖f x‖ ^ 2 + ‖g x‖ ^ 2) / 2
        rw [norm_mul]
        nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
      _ = _ := by
        simp only [div_eq_mul_inv, integral_mul_const, integral_add hf hg, I₁, I₂]
  have hc : s * ‖J‖ < 1 := (mul_le_mul_of_nonneg_left hJ hs.le).trans_lt (by
    nlinarith only [hI₁, hI₂])
  by_contra hn
  have hD : m₁ - m₂ = ((s : ℂ) * J) * (m₁ - m₂) := by
    have h := cauchyTransform_sub_eq_mul_integral_inv_sub_ofReal_mul μ u w hu hw
    change m₁ = cauchyTransform μ u at hf₁
    change m₂ = cauchyTransform μ w at hf₂
    rw [← hf₁, ← hf₂] at h
    change m₁ - m₂ = (w - u) * J at h
    rw [show w - u = (s : ℂ) * (m₁ - m₂) by dsimp [w, u]; ring] at h
    calc
      _ = (s : ℂ) * (m₁ - m₂) * J := h
      _ = _ := by ring
  have he : (s : ℂ) * J = 1 := mul_right_cancel₀ (sub_ne_zero.mpr hn) (hD.symm.trans (one_mul _).symm)
  have hnorm := congrArg norm he
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, norm_one] at hnorm
  exact hc.ne hnorm

/-- A variance-normalized modulus bound for a Pastur fixed point. -/
theorem norm_lt_one_div_sqrt_of_pastur_fixedPoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℝ) (hs : 0 < s) (z m : ℂ) (hz : 0 < z.im) (hm : m.im ≤ 0)
    (hfix : m = cauchyTransform μ (z - (s : ℂ) * m)) : ‖m‖ < 1 / Real.sqrt s := by
  have hw := pastur_shift_im_pos s hs.le hz hm
  have hn := norm_cauchyTransform_sq_le_integral_norm_inv_sub_ofReal_sq μ _ hw
  rw [← hfix] at hn
  have hsq : s * ‖m‖ ^ 2 < 1 :=
    (mul_le_mul_of_nonneg_left hn hs.le).trans_lt
      (mul_integral_norm_inv_sub_ofReal_sq_lt_one_of_pastur_fixedPoint μ s hs z m hz hm hfix)
  have hr := Real.sqrt_pos.mpr hs
  apply (lt_div_iff₀ hr).mpr
  apply (sq_lt_sq₀ (by positivity) zero_le_one).mp
  rw [mul_pow, Real.sq_sqrt hs.le, one_pow, mul_comm]
  exact hsq

/-- The density-driving imaginary-part bound with the paper's variance
parameter (s). -/
theorem neg_im_le_inv_sqrt_of_pastur_fixedPoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℝ) (hs : 0 < s) (z m : ℂ) (hz : 0 < z.im) (hm : m.im ≤ 0)
    (hfix : m = cauchyTransform μ (z - (s : ℂ) * m)) : -m.im ≤ 1 / Real.sqrt s :=
  ((neg_le_abs _).trans (Complex.abs_im_le_norm m)).trans
    (norm_lt_one_div_sqrt_of_pastur_fixedPoint μ s hs z m hz hm hfix).le

end HeatFlow
