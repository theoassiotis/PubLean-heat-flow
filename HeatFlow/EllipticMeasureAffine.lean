module

public import HeatFlow.EllipticMeasureRotation
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory

namespace HeatFlow

/-- Full nonzero complex scaling of the ellipse density, with the
variance and pseudocovariance transformed by ‖u‖² and u² respectively. -/
theorem ellipticMeasure_complexScale (S : ℝ) (c : ℂ) (hS : 0 < S) (hc : ‖c‖ < S)
    (u : ℂ) (hu : u ≠ 0) :
    (ellipticMeasure S c).map (fun z => u * z) =
      ellipticMeasure (Complex.normSq u * S) (u ^ 2 * c) := by
  let r : ℝ := ‖u‖
  let v : ℂ := u / (r : ℂ)
  have hr : 0 < r := norm_pos_iff.mpr hu
  have hv : ‖v‖ = 1 := by
    simp [v, r, Complex.norm_real, norm_ne_zero_iff.mpr hu]
  have hrv : (r : ℂ) * v = u := by
    exact mul_div_cancel₀ u (Complex.ofReal_ne_zero.mpr hr.ne')
  have hS' : 0 < r ^ 2 * S := mul_pos (sq_pos_of_pos hr) hS
  have hc' : ‖(r : ℂ) ^ 2 * c‖ < r ^ 2 * S := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left hc (sq_pos_of_pos hr)
  have hcv : v ^ 2 * ((r : ℂ) ^ 2 * c) = u ^ 2 * c := by
    calc
      _ = ((r : ℂ) * v) ^ 2 * c := by ring
      _ = _ := by rw [hrv]
  calc
    _ = ((ellipticMeasure S c).map (fun z : ℂ => (r : ℂ) * z)).map (fun z => v * z) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext z
      change u * z = v * ((r : ℂ) * z)
      rw [show v * ((r : ℂ) * z) = ((r : ℂ) * v) * z by ring, hrv]
    _ = ellipticMeasure (r ^ 2 * S) (v ^ 2 * ((r : ℂ) ^ 2 * c)) := by
      rw [ellipticMeasure_scale S c hS hc r hr,
        ellipticMeasure_unitPhase (r ^ 2 * S) ((r : ℂ) ^ 2 * c) hS' hc' v hv]
    _ = _ := by rw [hcv, Complex.normSq_eq_norm_sq]

/-- The full complex affine pushforward in the limiting ellipse law. -/
theorem translate_ellipticMeasure_complexScale (S : ℝ) (c : ℂ)
    (hS : 0 < S) (hc : ‖c‖ < S) (b u : ℂ) (hu : u ≠ 0) :
    translate b (ellipticMeasure (Complex.normSq u * S) (u ^ 2 * c)) =
      (ellipticMeasure S c).map (fun z => b + u * z) := by
  rw [← ellipticMeasure_complexScale S c hS hc u hu, translate,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end HeatFlow
