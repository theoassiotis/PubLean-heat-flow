module

public import HeatFlow.EllipticMeasure
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace HeatFlow

/-- The exact area of the support ellipse on the nondegenerate source domain. -/
theorem volume_ellipse (S : ℝ) (c : ℂ) (hS : 0 < S) (hc : ‖c‖ < S) :
    volume (ellipse S c) = ENNReal.ofReal (Real.pi * (S ^ 2 - ‖c‖ ^ 2) / S) := by
  have hd := ellipseCLM_det_pos S c hS hc
  rw [ellipse_eq_image_closedBall, Measure.addHaar_image_continuousLinearMap,
    abs_of_pos hd, ellipseCLM_det S c hS, Complex.volume_closedBall]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  have hp : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [hp, ← ENNReal.ofReal_mul (le_of_lt (by
    rw [← ellipseCLM_det S c hS]
    exact hd))]
  congr 1
  ring

/-- The strict covariance ellipse is the closure of its interior. -/
theorem closure_interior_ellipse (S : ℝ) (c : ℂ) (hS : 0 < S) (hc : ‖c‖ < S) :
    closure (interior (ellipse S c)) = ellipse S c := by
  let e := (ellipseCLM S c).toContinuousLinearEquivOfDetNeZero
    (ellipseCLM_det_pos S c hS hc).ne'
  have he : ellipse S c = e '' Metric.closedBall 0 1 := ellipse_eq_image_closedBall S c
  have hi := e.toHomeomorph.image_interior (Metric.closedBall (0 : ℂ) 1)
  change e '' interior (Metric.closedBall (0 : ℂ) 1) =
    interior (e '' Metric.closedBall (0 : ℂ) 1) at hi
  have hh := e.toHomeomorph.image_closure (interior (Metric.closedBall (0 : ℂ) 1))
  change e '' closure (interior (Metric.closedBall (0 : ℂ) 1)) =
    closure (e '' interior (Metric.closedBall (0 : ℂ) 1)) at hh
  rw [he, ← hi, ← hh, interior_closedBall (0 : ℂ) one_ne_zero,
    closure_ball (0 : ℂ) one_ne_zero]

private theorem support_nonzero_smul (μ : Measure ℂ) (a : ℝ≥0∞) (ha : a ≠ 0) :
    (a • μ).support = μ.support := by
  ext x
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
  constructor
  · intro h U hU
    have hp := h U hU
    change 0 < a * μ U at hp
    exact (ENNReal.mul_pos_iff.mp hp).2
  · intro h U hU
    change 0 < a * μ U
    exact ENNReal.mul_pos_iff.mpr ⟨pos_iff_ne_zero.mpr ha, h U hU⟩

/-- The density has exactly the closed support ellipse, not just
concentration on a possibly larger set. No boundary planar density is asserted. -/
theorem support_ellipticMeasure (S : ℝ) (c : ℂ) (hS : 0 < S) (hc : ‖c‖ < S) :
    (ellipticMeasure S c).support = ellipse S c := by
  have hd : 0 < S ^ 2 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have ha : ENNReal.ofReal (S / (Real.pi * (S ^ 2 - ‖c‖ ^ 2))) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (div_pos hS (mul_pos Real.pi_pos hd))
  have hi : interior (ellipse S c) ⊆ (volume.restrict (ellipse S c)).support := by
    simpa only [Measure.support_eq_univ, inter_univ] using
      (volume : Measure ℂ).interior_inter_support (s := ellipse S c)
  have hh : ellipse S c ⊆ (volume.restrict (ellipse S c)).support := by
    have hcl := closure_minimal hi (Measure.isClosed_support)
    simpa only [closure_interior_ellipse S c hS hc] using hcl
  apply Subset.antisymm (support_ellipticMeasure_subset S c)
  simpa only [ellipticMeasure, support_nonzero_smul _ _ ha] using hh

end HeatFlow
