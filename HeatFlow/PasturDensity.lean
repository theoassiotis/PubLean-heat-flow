module

public import HeatFlow.PasturFixedPoint
public import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HeatFlow

private theorem im_real_add_mul_I (x η : ℝ) :
    ((x : ℂ) + (η : ℂ) * Complex.I).im = η := by
  simp [Complex.add_im, Complex.mul_im]

private theorem normSq_real_add_mul_I_sub (x η y : ℝ) :
    ‖(x : ℂ) + (η : ℂ) * Complex.I - (y : ℂ)‖ ^ 2 = (x - y) ^ 2 + η ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, pow_two]

/-- Averaging the normalized Cauchy density is exactly the negative
imaginary part of the actual Cauchy transform divided by `π`. -/
theorem lintegral_cauchyPDF_eq_neg_im_cauchyTransform_div_pi
    (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) (η : ℝ≥0) (hη : 0 < η) :
    (∫⁻ y : ℝ, cauchyPDF y η x ∂μ) =
      ENNReal.ofReal (-(cauchyTransform μ ((x : ℂ) + ((η : ℝ) : ℂ) * Complex.I)).im / Real.pi) := by
  let w : ℂ := (x : ℂ) + ((η : ℝ) : ℂ) * Complex.I
  have hηR : 0 < (η : ℝ) := hη
  have hw : 0 < w.im := (im_real_add_mul_I x η).symm ▸ hηR
  have hF (y : ℝ) :
      cauchyPDFReal y η x = (Real.pi⁻¹ * (η : ℝ)) * ‖(w - (y : ℂ))⁻¹‖ ^ 2 := by
    rw [cauchyPDFReal_def, norm_inv, inv_pow]
    change _ = _ * (‖(x : ℂ) + ((η : ℝ) : ℂ) * Complex.I - (y : ℂ)‖ ^ 2)⁻¹
    rw [normSq_real_add_mul_I_sub]
  have hi : Integrable (fun y : ℝ => cauchyPDFReal y η x) μ := by
    simp_rw [hF]
    exact (integrable_norm_inv_sub_ofReal_sq μ w hw).const_mul _
  rw [show (∫⁻ y : ℝ, cauchyPDF y η x ∂μ) =
    ∫⁻ y : ℝ, ENNReal.ofReal (cauchyPDFReal y η x) ∂μ from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun y => (cauchyPDF_pos y hη.ne' x).le)]
  simp_rw [hF, integral_const_mul]
  change ENNReal.ofReal _ = ENNReal.ofReal (-(cauchyTransform μ w).im / Real.pi)
  rw [neg_im_cauchyTransform_eq_mul_integral_norm_inv_sub_ofReal_sq μ w hw,
    show w.im = (η : ℝ) from im_real_add_mul_I x η]
  congr 1
  ring

private theorem integral_cauchyMeasure_eq_mul (a : ℝ) (η : ℝ≥0) (hη : η ≠ 0) (f : ℝ → ℝ) :
    (∫ x : ℝ, f x ∂cauchyMeasure a η) = ∫ x : ℝ, cauchyPDFReal a η x * f x := by
  rw [cauchyMeasure_of_scale_ne_zero a hη,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF a η)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  simp_rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos a hη _).le, smul_eq_mul]

private theorem cauchyPDFReal_affine (a : ℝ) (η : ℝ≥0) (hη : 0 < η) (x : ℝ) :
    cauchyPDFReal 0 1 x = (η : ℝ) * cauchyPDFReal a η (a + (η : ℝ) * x) := by
  have hη' : (η : ℝ) ≠ 0 := by exact_mod_cast hη.ne'
  have he : (a + (η : ℝ) * x - a) / (η : ℝ) = x := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hη']
  simp only [cauchyPDFReal_def', NNReal.coe_one, inv_one, mul_one, sub_zero, div_one, he]
  rw [NNReal.coe_inv]
  field_simp

private theorem integral_affine_cauchyMeasure (a : ℝ) (η : ℝ≥0) (hη : 0 < η) (f : ℝ → ℝ) :
    (∫ t : ℝ, f (a + (η : ℝ) * t) ∂cauchyMeasure 0 1) = ∫ x, f x ∂cauchyMeasure a η := by
  have hηR : 0 < (η : ℝ) := hη
  rw [integral_cauchyMeasure_eq_mul 0 1 one_ne_zero, integral_cauchyMeasure_eq_mul a η hη.ne']
  simp_rw [cauchyPDFReal_affine a η hη, mul_assoc, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun t : ℝ => cauchyPDFReal a η (a + t) * f (a + t)),
    integral_add_left_eq_self a (μ := volume) (f := fun t => cauchyPDFReal a η t * f t)]
  simp only [smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr hηR.le), ← mul_assoc,
    mul_inv_cancel₀ hηR.ne', one_mul]

private theorem map_standardCauchy_affine (a : ℝ) (η : ℝ≥0) (hη : 0 < η) :
    (cauchyMeasure 0 1).map (fun t : ℝ => a + (η : ℝ) * t) = cauchyMeasure a η := by
  ext S hS
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hi := integral_affine_cauchyMeasure a η hη (S.indicator (fun _ => (1 : ℝ)))
  rw [← integral_map (by fun_prop : Measurable (fun t : ℝ => a + (η : ℝ) * t)).aemeasurable
    (measurable_const.indicator hS).aestronglyMeasurable] at hi
  simpa only [integral_indicator_const _ hS, smul_eq_mul, mul_one, measureReal_def] using hi

/-- Add independent centered Cauchy noise of scale `η` to a real measure. -/
def cauchySmoothedMeasure (μ : Measure ℝ) (η : ℝ≥0) : Measure ℝ :=
  (μ.prod (cauchyMeasure 0 1)).map (fun p : ℝ × ℝ => p.1 + (η : ℝ) * p.2)

theorem isProbabilityMeasure_cauchySmoothedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (η : ℝ≥0) : IsProbabilityMeasure (cauchySmoothedMeasure μ η) := by
  unfold cauchySmoothedMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1 + (η : ℝ) * p.2)).aemeasurable).mpr inferInstance

private theorem cauchySmoothedMeasure_apply (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (η : ℝ≥0) (hη : 0 < η) {S : Set ℝ} (hS : MeasurableSet S) :
    cauchySmoothedMeasure μ η S = ∫⁻ x in S, ∫⁻ y : ℝ, cauchyPDF y η x ∂μ := by
  have hm : Measurable (fun p : ℝ × ℝ => p.1 + (η : ℝ) * p.2) := by fun_prop
  rw [cauchySmoothedMeasure, Measure.map_apply hm hS, Measure.prod_apply (hS.preimage hm)]
  have hprod : Measurable (fun p : ℝ × ℝ => cauchyPDF p.1 η p.2) := by
    simp only [cauchyPDF_def, cauchyPDFReal_def]
    fun_prop
  calc
    _ = ∫⁻ y : ℝ, ∫⁻ x in S, cauchyPDF y η x ∂volume ∂μ := by
      apply lintegral_congr
      intro y
      change cauchyMeasure 0 1 ((fun t : ℝ => y + (η : ℝ) * t) ⁻¹' S) = _
      rw [← Measure.map_apply (by fun_prop : Measurable (fun t : ℝ => y + (η : ℝ) * t)) hS,
        map_standardCauchy_affine y η hη, cauchyMeasure_of_scale_ne_zero y hη.ne',
        withDensity_apply _ hS]
    _ = _ := lintegral_lintegral_swap hprod.aemeasurable


/-- Independent Cauchy smoothing tends weakly to the original probability as the scale tends to zero. -/
theorem weakly_cauchySmoothedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (η : ℕ → ℝ≥0) (hη : Tendsto (fun n => (η n : ℝ)) atTop (𝓝 0)) :
    Weakly atTop (fun n => cauchySmoothedMeasure μ (η n)) μ := by
  intro f
  let P := μ.prod (cauchyMeasure 0 1)
  let F (n : ℕ) (p : ℝ × ℝ) := f (p.1 + (η n : ℝ) * p.2)
  let L (p : ℝ × ℝ) := f p.1
  have hF (n : ℕ) : Continuous (F n) := f.continuous.comp (by fun_prop)
  have hpt (p : ℝ × ℝ) : Tendsto (fun n => F n p) atTop (𝓝 (L p)) := by
    have ha : Tendsto (fun n => p.1 + (η n : ℝ) * p.2) atTop (𝓝 p.1) := by
      simpa only [zero_mul, add_zero] using (hη.mul tendsto_const_nhds).const_add p.1
    exact f.continuous.continuousAt.tendsto.comp ha
  have hlim : Tendsto (fun n => ∫ p, F n p ∂P) atTop (𝓝 (∫ p, L p ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (hF n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun p => f.norm_coe_le_norm _) (ae_of_all _ hpt)
  have hn (n : ℕ) : (∫ x, f x ∂cauchySmoothedMeasure μ (η n)) = ∫ p, F n p ∂P :=
    integral_map (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1 + (η n : ℝ) * p.2)).aemeasurable
      f.continuous.aestronglyMeasurable
  have hL : (∫ x, f x ∂μ) = ∫ p, L p ∂P := by
    have h := integral_map (μ := P) measurable_fst.aemeasurable f.continuous.aestronglyMeasurable
    simpa only [P, Measure.map_fst_prod, measure_univ, one_smul, L] using h
  simp_rw [hn, hL]
  exact hlim

private theorem cauchySmoothedMeasure_apply_le_of_neg_im_cauchyTransform_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (C : ℝ) (η : ℝ≥0) (hη : 0 < η)
    {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, -(cauchyTransform μ ((x : ℂ) + ((η : ℝ) : ℂ) * Complex.I)).im ≤ C) :
    cauchySmoothedMeasure μ η S ≤ ENNReal.ofReal (C / Real.pi) * (volume : Measure ℝ) S := by
  rw [cauchySmoothedMeasure_apply μ η hη hS]
  simp_rw [lintegral_cauchyPDF_eq_neg_im_cauchyTransform_div_pi μ _ η hη]
  calc
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal (C / Real.pi) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h x hx) Real.pi_pos.le)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

private def cauchyApproximationScale (n : ℕ) : ℝ≥0 := ⟨((n : ℝ) + 1)⁻¹, by positivity⟩

private theorem cauchyApproximationScale_pos (n : ℕ) : 0 < cauchyApproximationScale n := by
  change 0 < ((n : ℝ) + 1)⁻¹
  positivity

private theorem tendsto_cauchyApproximationScale :
    Tendsto (fun n => (cauchyApproximationScale n : ℝ)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- A uniform upper-half-plane bound on the negative imaginary part of an
actual probability's Cauchy transform gives the sharp Lebesgue domination. -/
theorem measure_le_of_neg_im_cauchyTransform_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (C : ℝ)
    (h : ∀ (x η : ℝ), 0 < η →
      -(cauchyTransform μ ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤ C) :
    μ ≤ ENNReal.ofReal (C / Real.pi) • (volume : Measure ℝ) := by
  let η := cauchyApproximationScale
  have hη := cauchyApproximationScale_pos
  have hηlim := tendsto_cauchyApproximationScale
  let B : Measure ℝ := ENNReal.ofReal (C / Real.pi) • volume
  let _ : B.OuterRegular := Measure.OuterRegular.smul volume ENNReal.ofReal_ne_top
  have hdom (n : ℕ) : cauchySmoothedMeasure μ (η n) ≤ B := by
    apply Measure.le_iff.mpr
    intro S hS
    change _ ≤ (ENNReal.ofReal (C / Real.pi) • (volume : Measure ℝ)) S
    rw [smul_apply, smul_eq_mul]
    exact cauchySmoothedMeasure_apply_le_of_neg_im_cauchyTransform_le μ C (η n) (hη n) hS
      (fun x _ => h x (η n) (hη n))
  let ν (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨cauchySmoothedMeasure μ (η n), isProbabilityMeasure_cauchySmoothedMeasure μ (η n)⟩
  let P : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have hlim : Tendsto ν atTop (𝓝 P) :=
    (weakly_iff_tendsto_probabilityMeasure atTop ν P).mp (weakly_cauchySmoothedMeasure μ η hηlim)
  have ho (O : Set ℝ) (hO : IsOpen O) : μ O ≤ B O := by
    have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hO
    change μ O ≤ liminf (fun n => cauchySmoothedMeasure μ (η n) O) atTop at hl
    refine hl.trans ?_
    have hh : liminf (fun n => cauchySmoothedMeasure μ (η n) O) atTop ≤
        liminf (fun _ : ℕ => B O) atTop :=
      liminf_le_liminf (Eventually.of_forall (fun n => hdom n O))
    rwa [liminf_const] at hh
  apply Measure.le_iff.mpr
  intro S _
  change μ S ≤ B S
  rw [S.measure_eq_iInf_isOpen B]
  exact le_iInf fun O => le_iInf fun hSO => le_iInf fun hO => (measure_mono hSO).trans (ho O hO)

/-- The exact density receiver for Lemma 5.1. A probability whose Cauchy
transform solves the scalar Pastur equation is dominated by Lebesgue measure
with the source's constant `1 / (π * √s)`. -/
theorem measure_le_inv_pi_mul_sqrt_of_pastur
    (μ₀ μ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (s : ℝ) (hs : 0 < s)
    (h : ∀ z : ℂ, 0 < z.im →
      cauchyTransform μ z = cauchyTransform μ₀ (z - (s : ℂ) * cauchyTransform μ z)) :
    μ ≤ ENNReal.ofReal (1 / (Real.pi * Real.sqrt s)) • (volume : Measure ℝ) := by
  have hh (x η : ℝ) (hη : 0 < η) :
      -(cauchyTransform μ ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤ 1 / Real.sqrt s := by
    let z : ℂ := (x : ℂ) + (η : ℂ) * Complex.I
    have hz : 0 < z.im := (im_real_add_mul_I x η).symm ▸ hη
    exact neg_im_le_inv_sqrt_of_pastur_fixedPoint μ₀ s hs z (cauchyTransform μ z) hz
      (im_cauchyTransform_neg μ z hz).le (h z hz)
  have he : (1 / Real.sqrt s) / Real.pi = 1 / (Real.pi * Real.sqrt s) := by
    field_simp
  simpa only [he] using measure_le_of_neg_im_cauchyTransform_le μ (1 / Real.sqrt s) hh


/-- The Cauchy transform throughout the open upper half-plane determines a real
probability measure. This applies to probabilities without a support bound. -/
theorem measure_eq_of_cauchyTransform_eq_on_upperHalfPlane
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → cauchyTransform μ z = cauchyTransform ν z) : μ = ν := by
  let η := cauchyApproximationScale
  have hs (n : ℕ) : cauchySmoothedMeasure μ (η n) = cauchySmoothedMeasure ν (η n) := by
    ext S hS
    have hη : 0 < η n := cauchyApproximationScale_pos n
    rw [cauchySmoothedMeasure_apply μ _ hη hS, cauchySmoothedMeasure_apply ν _ hη hS]
    apply lintegral_congr
    intro x
    rw [lintegral_cauchyPDF_eq_neg_im_cauchyTransform_div_pi μ x _ hη,
      lintegral_cauchyPDF_eq_neg_im_cauchyTransform_div_pi ν x _ hη, h]
    rwa [im_real_add_mul_I]
  let μs (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨cauchySmoothedMeasure μ (η n), isProbabilityMeasure_cauchySmoothedMeasure μ (η n)⟩
  let νs (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨cauchySmoothedMeasure ν (η n), isProbabilityMeasure_cauchySmoothedMeasure ν (η n)⟩
  let μp : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  let νp : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  have hμt : Tendsto μs atTop (𝓝 μp) :=
    (weakly_iff_tendsto_probabilityMeasure atTop μs μp).mp
      (weakly_cauchySmoothedMeasure μ η tendsto_cauchyApproximationScale)
  have hνt : Tendsto νs atTop (𝓝 νp) :=
    (weakly_iff_tendsto_probabilityMeasure atTop νs νp).mp
      (weakly_cauchySmoothedMeasure ν η tendsto_cauchyApproximationScale)
  have he : μs = νs := funext fun n => ProbabilityMeasure.toMeasure_injective (hs n)
  rw [← he] at hνt
  exact congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ)) (tendsto_nhds_unique hμt hνt)


/-- A uniform (O(\eta)) upper bound on the negative imaginary part over
a finite-volume open set excludes that set from the actual probability law. -/
theorem measure_open_eq_zero_of_neg_im_cauchyTransform_le_mul
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {U : Set ℝ}
    (hU : IsOpen U) (hvol : (volume : Measure ℝ) U < ∞)
    (C η₀ : ℝ) (hη₀ : 0 < η₀)
    (h : ∀ x ∈ U, ∀ η : ℝ, 0 < η → η < η₀ →
      -(cauchyTransform μ ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤ C * η) :
    μ U = 0 := by
  let η := cauchyApproximationScale
  let ν (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨cauchySmoothedMeasure μ (η n), isProbabilityMeasure_cauchySmoothedMeasure μ (η n)⟩
  let P : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have hlim : Tendsto ν atTop (𝓝 P) :=
    (weakly_iff_tendsto_probabilityMeasure atTop ν P).mp
      (weakly_cauchySmoothedMeasure μ η tendsto_cauchyApproximationScale)
  have hμ := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU
  change μ U ≤ liminf (fun n => cauchySmoothedMeasure μ (η n) U) atTop at hμ
  let B (n : ℕ) := ENNReal.ofReal (C * (η n : ℝ) / Real.pi) * (volume : Measure ℝ) U
  have hle : ∀ᶠ n in atTop, cauchySmoothedMeasure μ (η n) U ≤ B n := by
    filter_upwards [tendsto_cauchyApproximationScale.eventually (gt_mem_nhds hη₀)] with n hn
    exact cauchySmoothedMeasure_apply_le_of_neg_im_cauchyTransform_le μ _ (η n)
      (cauchyApproximationScale_pos n) hU.measurableSet
      (fun x hx => h x hx (η n) (cauchyApproximationScale_pos n) hn)
  have ht : Tendsto (fun n => C * (η n : ℝ) / Real.pi) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      (tendsto_cauchyApproximationScale.const_mul C).div_const Real.pi
  have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [B, Function.comp_apply, ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const ht' (Or.inr hvol.ne)
  exact le_antisymm (hμ.trans ((liminf_le_liminf hle).trans_eq hB.liminf_eq)) bot_le

end HeatFlow
