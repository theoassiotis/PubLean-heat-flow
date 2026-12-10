module

public import OV.RadialSquare

/-! # Lebesgue measure under the complex radial square map -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace OV.MatrixModel

theorem complex_halfSquare_lintegral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : ℂ, f (‖z‖ ^ 2 / 2) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (p.1 ^ 2 / 2)) := by
    fun_prop
  calc
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * f (p.1 ^ 2 / 2) := by
      rw [← Complex.lintegral_comp_polarCoord_symm]
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p _
      change ENNReal.ofReal p.1 * f (‖Complex.polarCoord.symm p‖ ^ 2 / 2) = _
      rw [Complex.norm_polarCoord_symm, sq_abs]
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ _θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * f (r ^ 2 / 2) := setLIntegral_prod _ hm.aemeasurable
    _ = ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * f (r ^ 2 / 2) := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
        sub_neg_eq_add, ← two_mul]
      rw [lintegral_mul_const]
      · exact mul_comm _ _
      · fun_prop
    _ = _ := by rw [lintegral_halfSquare]

end OV.MatrixModel
