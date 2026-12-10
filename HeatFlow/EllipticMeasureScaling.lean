module

public import HeatFlow.EllipticMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory

namespace HeatFlow

/-- Positive real dilation of the exact ellipse map scales both covariance parameters by r². -/
theorem ellipseCLM_scale (S : ℝ) (c : ℂ) (r : ℝ) (hr : 0 < r) (z : ℂ) :
    ellipseCLM (r ^ 2 * S) ((r : ℂ) ^ 2 * c) z = (r : ℂ) * ellipseCLM S c z := by
  have hs : Real.sqrt (r ^ 2 * S) = r * Real.sqrt S := by
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, abs_of_pos hr]
  simp only [ellipseCLM_apply, hs, Complex.ofReal_mul]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

/-- Restoring a positive real scale preserves the limiting ellipse density. -/
theorem ellipticMeasure_scale (S : ℝ) (c : ℂ) (hS : 0 < S) (hc : ‖c‖ < S)
    (r : ℝ) (hr : 0 < r) :
    (ellipticMeasure S c).map (fun z : ℂ => (r : ℂ) * z) =
      ellipticMeasure (r ^ 2 * S) ((r : ℂ) ^ 2 * c) := by
  have hS' : 0 < r ^ 2 * S := mul_pos (sq_pos_of_pos hr) hS
  have hc' : ‖(r : ℂ) ^ 2 * c‖ < r ^ 2 * S := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left hc (sq_pos_of_pos hr)
  rw [← uniformClosedDisk_map_ellipseCLM S c hS hc,
    ← uniformClosedDisk_map_ellipseCLM (r ^ 2 * S) ((r : ℂ) ^ 2 * c) hS' hc',
    Measure.map_map (by fun_prop) (ellipseCLM S c).continuous.measurable]
  congr 1
  funext z
  exact (ellipseCLM_scale S c r hr z).symm

end HeatFlow
