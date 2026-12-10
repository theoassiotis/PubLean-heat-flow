module

public import OV.ComplexGaussianDensity
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The radial substitution t=r^2/2, with its exact Jacobian -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace OV.MatrixModel

theorem halfSquare_image_Ioi : (fun r : ℝ => r ^ 2 / 2) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact div_pos (sq_pos_of_pos hr) (by norm_num)
  · intro ht
    change 0 < t at ht
    refine ⟨Real.sqrt (2 * t), Real.sqrt_pos.mpr (by positivity), ?_⟩
    change Real.sqrt (2 * t) ^ 2 / 2 = t
    rw [Real.sq_sqrt (by positivity)]
    ring

theorem lintegral_halfSquare (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * f (r ^ 2 / 2) = ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u ^ 2 / 2) r (Ioi 0) r := by
    intro r _
    convert (((hasDerivAt_id r).pow 2).div_const 2).hasDerivWithinAt using 1 <;> simp
  have hi : InjOn (fun r : ℝ => r ^ 2 / 2) (Ioi 0) := by
    intro r hr s hs he
    have hr0 : 0 < r := hr
    have hs0 : 0 < s := hs
    nlinarith
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi f
  rw [halfSquare_image_Ioi] at he
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |r| * f (r ^ 2 / 2) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change ENNReal.ofReal r * f (r ^ 2 / 2) = ENNReal.ofReal |r| * f (r ^ 2 / 2)
      rw [abs_of_pos hr]
    _ = _ := he.symm

end OV.MatrixModel
