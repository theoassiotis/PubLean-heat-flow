module

public import HeatFlow.EllipticMeasure
public import HeatFlow.Semicircle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The real projection of the actual uniform disk is the variance-one semicircle law. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Metric
open scoped ENNReal

namespace HeatFlow

private theorem volume_disk_vertical_slice (x : ℝ) :
    volume {y : ℝ | x^2 + y^2 ≤ 1} = ENNReal.ofReal (2 * Real.sqrt (1-x^2)) := by
  by_cases hx : x^2 ≤ 1
  · have hs := Real.sq_sqrt (sub_nonneg.mpr hx)
    have he : {y : ℝ | x^2 + y^2 ≤ 1} =
        Icc (-Real.sqrt (1-x^2)) (Real.sqrt (1-x^2)) := by
      ext y
      simp only [mem_ofPred_eq, mem_Icc]
      constructor
      · intro hy
        constructor <;> nlinarith [sq_nonneg (y + Real.sqrt (1-x^2)),
          sq_nonneg (y - Real.sqrt (1-x^2)), Real.sqrt_nonneg (1-x^2)]
      · rintro ⟨h1,h2⟩
        nlinarith
    rw [he, Real.volume_Icc]
    congr 1
    ring
  · have he : {y : ℝ | x^2 + y^2 ≤ 1} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      nlinarith [sq_nonneg y]
    rw [he, measure_empty, Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero, ENNReal.ofReal_zero]

private theorem semicircleDensity_double (x : ℝ) :
    2 * semicircleDensity 1 (2*x) = Real.pi⁻¹ * (2 * Real.sqrt (1-x^2)) := by
  have hs : Real.sqrt (4 - (2*x)^2) = 2 * Real.sqrt (1-x^2) := by
    rw [show 4 - (2*x)^2 = 4*(1-x^2) by ring, Real.sqrt_mul (by norm_num)]
    norm_num
  unfold semicircleDensity
  norm_num only [one_pow, mul_one] at *
  rw [hs]
  field_simp

/-- Nonnegative test formula for the exact uniform disk projection. -/
theorem lintegral_uniformClosedDisk_double_re (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f (2*w.re) ∂uniformClosedDisk) =
      ∫⁻ x, f x * ENNReal.ofReal (semicircleDensity 1 x) := by
  classical
  rw [uniformClosedDisk, lintegral_smul_measure]
  have hcoord : (∫⁻ w in closedBall (0 : ℂ) 1, f (2*w.re)) =
      ∫⁻ p : ℝ × ℝ, (if p.1^2+p.2^2 ≤ 1 then f (2*p.1) else 0) := by
    rw [← lintegral_indicator measurableSet_closedBall]
    have h := Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      ((closedBall (0 : ℂ) 1).indicator (fun w => f (2*w.re)))
    rw [← h]
    apply lintegral_congr
    intro p
    change (closedBall (0 : ℂ) 1).indicator (fun w => f (2*w.re))
      (⟨p.1,p.2⟩ : ℂ) = _
    have he : (⟨p.1,p.2⟩ : ℂ) ∈ closedBall 0 1 ↔ p.1^2+p.2^2 ≤ 1 := by
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num only [one_pow]
      simp only [pow_two]
    change (if (⟨p.1,p.2⟩ : ℂ) ∈ closedBall 0 1 then f (2*p.1) else 0) = _
    rw [he]
  rw [hcoord]
  change ENNReal.ofReal Real.pi⁻¹ * (∫⁻ p : ℝ × ℝ,
    (if p.1^2+p.2^2 ≤ 1 then f (2*p.1) else 0) ∂((volume : Measure ℝ).prod volume)) = _
  rw [lintegral_prod]
  · have hs (x : ℝ) : (∫⁻ y : ℝ, if x^2+y^2 ≤ 1 then f (2*x) else 0) =
        f (2*x) * ENNReal.ofReal (2 * Real.sqrt (1-x^2)) := by
      change (∫⁻ y : ℝ, {y : ℝ | x^2+y^2 ≤ 1}.indicator (fun _ => f (2*x)) y) = _
      rw [lintegral_indicator_const (measurableSet_le (by fun_prop) measurable_const), volume_disk_vertical_slice, mul_comm]
    simp_rw [hs]
    have he (x : ℝ) : ENNReal.ofReal Real.pi⁻¹ *
        (f (2*x) * ENNReal.ofReal (2 * Real.sqrt (1-x^2))) =
        ENNReal.ofReal 2 * (f (2*x) * ENNReal.ofReal (semicircleDensity 1 (2*x))) := by
      calc
        _ = f (2*x) * (ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (2 * Real.sqrt (1-x^2))) := by ring
        _ = f (2*x) * ENNReal.ofReal (Real.pi⁻¹ * (2 * Real.sqrt (1-x^2))) := by
          exact congrArg (fun a : ℝ≥0∞ => f (2*x) * a)
            (ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)).symm
        _ = f (2*x) * ENNReal.ofReal (2 * semicircleDensity 1 (2*x)) := by
          rw [semicircleDensity_double]
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; ring
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm : Measurable (fun x : ℝ => f x * ENNReal.ofReal (semicircleDensity 1 x)) :=
      hf.mul (continuous_semicircleDensity 1).measurable.ennreal_ofReal
    have hmap := lintegral_map (μ := (volume : Measure ℝ)) hm (measurable_const_mul (2:ℝ))
    rw [Real.map_volume_mul_left (by norm_num : (2:ℝ) ≠ 0), lintegral_smul_measure] at hmap
    rw [← hmap, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · exact ((hf.comp (by fun_prop)).ite
      (measurableSet_le (by fun_prop) measurable_const) measurable_const).aemeasurable

/-- The actual uniform disk projection has exactly the semicircle density. -/
theorem uniformClosedDisk_map_double_re :
    uniformClosedDisk.map (fun w : ℂ => 2*w.re) = semicircleMeasure 1 := by
  classical
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA, semicircleMeasure_eq_withDensity 1 zero_lt_one,
    withDensity_apply _ hA]
  have h := lintegral_uniformClosedDisk_double_re (A.indicator (fun _ => (1:ℝ≥0∞)))
    (measurable_const.indicator hA)
  rw [← lintegral_indicator_one (hA.preimage (by fun_prop))]
  convert h using 1
  · apply lintegral_congr
    intro w
    rfl
  · rw [← lintegral_indicator hA]
    apply lintegral_congr
    intro x
    change (if x ∈ A then ENNReal.ofReal (semicircleDensity 1 x) else 0) =
      (if x ∈ A then 1 else 0) * ENNReal.ofReal (semicircleDensity 1 x)
    by_cases hx : x ∈ A <;> simp only [hx, ite_true, ite_false, one_mul, zero_mul]

end HeatFlow
