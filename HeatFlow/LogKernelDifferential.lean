module

public import HeatFlow.PolynomialLogDistribution
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual locally integrable first derivatives of the planar logarithmic kernel. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped Topology

namespace HeatFlow

def logGradientRe (z : ℂ) : ℝ := z.re / ‖z‖ ^ 2
def logGradientIm (z : ℂ) : ℝ := z.im / ‖z‖ ^ 2

private theorem norm_div_norm_sq (r : ℝ) (_hr : 0 ≤ r) : r / r ^ 2 = r⁻¹ := by
  by_cases h : r = 0
  · simp [h]
  · field_simp

private theorem abs_logGradientRe_le (z : ℂ) : |logGradientRe z| ≤ ‖z‖⁻¹ := by
  simp only [logGradientRe, abs_div, abs_pow, abs_of_nonneg (norm_nonneg z)]
  calc
    _ ≤ ‖z‖ / ‖z‖ ^ 2 := div_le_div_of_nonneg_right (Complex.abs_re_le_norm z) (sq_nonneg _)
    _ = _ := norm_div_norm_sq _ (norm_nonneg z)

private theorem abs_logGradientIm_le (z : ℂ) : |logGradientIm z| ≤ ‖z‖⁻¹ := by
  simp only [logGradientIm, abs_div, abs_pow, abs_of_nonneg (norm_nonneg z)]
  calc
    _ ≤ ‖z‖ / ‖z‖ ^ 2 := div_le_div_of_nonneg_right (Complex.abs_im_le_norm z) (sq_nonneg _)
    _ = _ := norm_div_norm_sq _ (norm_nonneg z)

private theorem locallyIntegrable_norm_inv : LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) volume := by
  apply locallyIntegrable_of_norm_le_rpow
    (by simp [Complex.finrank_real_complex]) (α := 1) (C := 1)
  · norm_num [Complex.finrank_real_complex]
  · exact ae_of_all _ (fun z => by simp [Real.rpow_neg_one])
  · fun_prop

theorem locallyIntegrable_logGradientRe : LocallyIntegrable logGradientRe volume := by
  have hm : Measurable logGradientRe := by unfold logGradientRe; fun_prop
  apply locallyIntegrable_norm_inv.mono hm.aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))] using
      abs_logGradientRe_le z)

theorem locallyIntegrable_logGradientIm : LocallyIntegrable logGradientIm volume := by
  have hm : Measurable logGradientIm := by unfold logGradientIm; fun_prop
  apply locallyIntegrable_norm_inv.mono hm.aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))] using
      abs_logGradientIm_le z)

private theorem sq_norm_mk (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, pow_two]

private theorem log_norm_mk (x y : ℝ) : Real.log ‖(⟨x,y⟩ : ℂ)‖ = Real.log (x ^ 2 + y ^ 2) / 2 := by
  rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]
  simp only [Complex.normSq_apply, pow_two]

theorem hasDerivAt_log_norm_horizontal (t y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun x => Real.log ‖(⟨x,y⟩ : ℂ)‖) (logGradientRe ⟨t,y⟩) t := by
  have hpos : 0 < t ^ 2 + y ^ 2 := by nlinarith [sq_nonneg t, sq_pos_of_ne_zero hy]
  have he : (fun x => Real.log ‖(⟨x,y⟩ : ℂ)‖) = (fun x => Real.log (x ^ 2 + y ^ 2) / 2) :=
    funext (fun x => log_norm_mk x y)
  rw [he, logGradientRe, sq_norm_mk]
  have hh := ((((hasDerivAt_id t).pow 2).add_const (y ^ 2)).log hpos.ne').div_const 2
  convert hh using 1 <;> simp only [id_eq, Pi.pow_apply, mul_one]
  field_simp
  ring

theorem hasDerivAt_log_norm_vertical (x t : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y => Real.log ‖(⟨x,y⟩ : ℂ)‖) (logGradientIm ⟨x,t⟩) t := by
  have hpos : 0 < x ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t, sq_pos_of_ne_zero hx]
  have he : (fun y => Real.log ‖(⟨x,y⟩ : ℂ)‖) = (fun y => Real.log (x ^ 2 + y ^ 2) / 2) :=
    funext (fun y => log_norm_mk x y)
  rw [he, logGradientIm, sq_norm_mk]
  have hh := ((((hasDerivAt_id t).pow 2).const_add (x ^ 2)).log hpos.ne').div_const 2
  convert hh using 1 <;> simp only [id_eq, Pi.pow_apply, mul_one]
  field_simp
  ring

end HeatFlow
