module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Actual planar disk integrals in terms of radial circle means. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Real
open scoped ENNReal Topology

namespace HeatFlow

private theorem measurable_complex_polar_symm : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
  have he : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      (fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)) :=
    funext Complex.polarCoord_symm_apply
  rw [he]
  fun_prop

/-- Integrability is preserved by the actual planar polar-coordinate Jacobian. -/
theorem integrable_polar_pullback {f : ℂ → ℝ} (hf : Measurable f) (hint : Integrable f volume) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm p)) polarCoord.target volume := by
  refine ⟨((measurable_fst.mul (hf.comp measurable_complex_polar_symm)).aestronglyMeasurable.restrict), ?_⟩
  have hh := hint.hasFiniteIntegral
  change (∫⁻ z, ‖f z‖ₑ ∂volume) < ∞ at hh
  rw [← Complex.lintegral_comp_polarCoord_symm] at hh
  change (∫⁻ p in polarCoord.target, ‖p.1 * f (Complex.polarCoord.symm p)‖ₑ) < ∞
  convert hh using 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
  have hr : 0 ≤ p.1 := (show 0 < p.1 from hp.1).le
  simp only [eNorm_mul, Real.eNorm_of_nonneg hr, smul_eq_mul]

/-- The angular interval in the polar chart has exactly the usual circle mean. -/
theorem integral_angle_eq_circleAverage (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, f (circleMap 0 r θ)) =
      2 * Real.pi * circleAverage f 0 r := by
  have hp : Function.Periodic (fun θ => f (circleMap 0 r θ)) (2 * Real.pi) :=
    (periodic_circleMap 0 r).comp f
  have hh := hp.intervalIntegral_add_eq (-Real.pi) 0
  have hπ : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hπ, zero_add, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at hh
  rw [hh, circleAverage_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The complex polar chart agrees with the standard circle parametrization. -/
theorem complex_polar_symm_eq_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
  simp [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]

private theorem disk_polar_data {f : ℂ → ℝ} (hf : Measurable f) {R : ℝ}
    (hint : IntegrableOn f (ball 0 R) volume) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * f (circleMap 0 p.1 p.2))
      (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) volume ∧
    (∫ z in ball (0 : ℂ) R, f z) =
      ∫ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f (circleMap 0 p.1 p.2) := by
  let F := (ball (0 : ℂ) R).indicator f
  let S : Set (ℝ × ℝ) := Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi
  let h : ℝ × ℝ → ℝ := fun p => p.1 * f (circleMap 0 p.1 p.2)
  have hF : Integrable F volume := (integrable_indicator_iff measurableSet_ball).mpr hint
  have hpolar := integrable_polar_pullback (hf.indicator measurableSet_ball) hF
  have hSmeas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : S ⊆ polarCoord.target := fun p hp => ⟨hp.1.1, hp.2⟩
  have hS (p : ℝ × ℝ) (hp : p ∈ S) :
      p.1 * F (Complex.polarCoord.symm p) = h p := by
    have hm : Complex.polarCoord.symm p ∈ ball 0 R := by
      rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
      exact hp.1.2
    change p.1 * (ball (0 : ℂ) R).indicator f (Complex.polarCoord.symm p) = h p
    rw [indicator_of_mem hm]
    rcases p with ⟨r,θ⟩
    exact congrArg (fun z : ℂ => r * f z) (complex_polar_symm_eq_circleMap r θ)
  have hintS := (hpolar.mono_set hsub).congr_fun hS hSmeas
  refine ⟨hintS, ?_⟩
  calc
    _ = ∫ z, F z := (integral_indicator measurableSet_ball).symm
    _ = ∫ p in polarCoord.target, p.1 * F (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm F).symm
    _ = ∫ p in polarCoord.target, S.indicator h p := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      change p.1 * F (Complex.polarCoord.symm p) = S.indicator h p
      by_cases hr : p.1 < R
      · have hpS : p ∈ S := ⟨⟨hp.1, hr⟩, hp.2⟩
        rw [indicator_of_mem hpS]
        exact hS p hpS
      · have hpS : p ∉ S := fun hmem => hr hmem.1.2
        have hm : Complex.polarCoord.symm p ∉ ball 0 R := by
          simpa only [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1] using hr
        simp only [F, indicator_of_notMem hm, mul_zero, indicator_of_notMem hpS]
    _ = ∫ p in S, h p := by rw [setIntegral_indicator hSmeas, inter_eq_right.mpr hsub]

/-- A genuine disk integral is the radial integral of its circle means. -/
theorem integral_ball_zero_eq_circleAverage {f : ℂ → ℝ} (hf : Measurable f) {R : ℝ}
    (hint : IntegrableOn f (ball 0 R) volume) :
    (∫ z in ball (0 : ℂ) R, f z) =
      ∫ r in Ioo 0 R, 2 * Real.pi * r * circleAverage f 0 r := by
  obtain ⟨hpolar, heq⟩ := disk_polar_data hf hint
  rw [heq, Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  change (∫ θ in Ioo (-Real.pi) Real.pi, r * f (circleMap 0 r θ)) =
    2 * Real.pi * r * circleAverage f 0 r
  rw [integral_const_mul, integral_angle_eq_circleAverage]
  ring

/-- The radial circle-mean expression is genuinely integrable whenever the disk function is. -/
theorem integrableOn_radial_circleAverage {f : ℂ → ℝ} (hf : Measurable f) {R : ℝ}
    (hint : IntegrableOn f (ball 0 R) volume) :
    IntegrableOn (fun r => 2 * Real.pi * r * circleAverage f 0 r) (Ioo 0 R) volume := by
  have hpolar := (disk_polar_data hf hint).1
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hpolar
  have hh := hpolar.integral_prod_left
  apply hh.congr
  apply ae_of_all
  intro r
  change (∫ θ in Ioo (-Real.pi) Real.pi, r * f (circleMap 0 r θ)) =
    2 * Real.pi * r * circleAverage f 0 r
  rw [integral_const_mul, integral_angle_eq_circleAverage]
  ring

end HeatFlow
