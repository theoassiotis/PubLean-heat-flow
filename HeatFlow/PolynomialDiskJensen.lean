module

public import HeatFlow.PolynomialDiskMean
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual disk Jensen lower bounds for monic polynomials and continuous weights. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Real Set Metric
open scoped Topology ENNReal

namespace HeatFlow

/-- Exact planar area normalization of every positive-radius disk. -/
theorem real_volume_complex_ball (b : ℂ) (R : ℝ) (hR : 0 < R) :
    (volume : Measure ℂ).real (ball b R) = Real.pi * R ^ 2 := by
  simp [Measure.real, Complex.volume_ball, hR.le, ENNReal.toReal_mul, mul_comm]

/-- The finite weighted Jensen inequality on a disk. Root values are handled AE,
so the library convention log(0)=0 does not create a false pointwise identity. -/
theorem disk_jensen_polynomial_exp_weight {p : Polynomial ℂ} (hp : p.Monic)
    (W : ℂ → ℝ) (hW : Continuous W) (b : ℂ) (R : ℝ) (hR : 0 < R) :
    Real.pi * R ^ 2 * Real.exp ((Real.pi * R ^ 2)⁻¹ *
      (∫ z in ball b R, 2 * Real.log ‖p.eval z‖ - W z)) ≤
      ∫ z in ball b R, ‖p.eval z‖ ^ 2 * Real.exp (-W z) := by
  let A : ℂ → ℝ := fun z => 2 * Real.log ‖p.eval z‖ - W z
  let H : ℂ → ℝ := fun z => ‖p.eval z‖ ^ 2 * Real.exp (-W z)
  have hloglocal : LocallyIntegrable (fun z : ℂ => Real.log ‖p.eval z‖) volume := by
    have he : polynomialLogPotential 1 p = (fun z : ℂ => Real.log ‖p.eval z‖) := by
      funext z
      rw [polynomialLogPotential]
      norm_num
    rw [← he]
    exact locallyIntegrable_polynomialLogPotential 1 hp
  have hlog : IntegrableOn (fun z : ℂ => Real.log ‖p.eval z‖) (ball b R) volume :=
    (hloglocal.integrableOn_isCompact (isCompact_closedBall b R)).mono_set ball_subset_closedBall
  have hWi : IntegrableOn W (ball b R) volume :=
    (hW.continuousOn.integrableOn_compact (isCompact_closedBall b R)).mono_set ball_subset_closedBall
  have hAi : IntegrableOn A (ball b R) volume := (hlog.const_mul 2).sub hWi
  have hHcont : Continuous H := (p.continuous.norm.pow 2).mul (Real.continuous_exp.comp hW.neg)
  have hHi : IntegrableOn H (ball b R) volume :=
    (hHcont.continuousOn.integrableOn_compact (isCompact_closedBall b R)).mono_set ball_subset_closedBall
  have hae : (Real.exp ∘ A) =ᵐ[volume.restrict (ball b R)] H := by
    filter_upwards [ae_restrict_of_ae (ae_eval_ne_zero p hp.ne_zero)] with z hz
    have hpos : 0 < ‖p.eval z‖ := norm_pos_iff.mpr hz
    have he : Real.exp (2 * Real.log ‖p.eval z‖) = ‖p.eval z‖ ^ 2 := by
      calc
        _ = Real.exp (Real.log ‖p.eval z‖ + Real.log ‖p.eval z‖) := by congr 1; ring
        _ = _ := by rw [Real.exp_add, Real.exp_log hpos]; ring
    change Real.exp (2 * Real.log ‖p.eval z‖ - W z) = ‖p.eval z‖ ^ 2 * Real.exp (-W z)
    rw [sub_eq_add_neg, Real.exp_add, he]
  have hEi : IntegrableOn (Real.exp ∘ A) (ball b R) volume := hHi.congr hae.symm
  have h0 : (volume : Measure ℂ) (ball b R) ≠ 0 := by
    rw [Complex.volume_ball]
    apply mul_ne_zero
    · exact pow_ne_zero 2 (ENNReal.ofReal_ne_zero_iff.mpr hR)
    · exact ENNReal.coe_ne_zero.mpr NNReal.pi_ne_zero
  have ht : (volume : Measure ℂ) (ball b R) ≠ ∞ :=
    ne_of_lt ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall b R).measure_lt_top)
  have hj := convexOn_exp.map_set_average_le continuousOn_exp isClosed_univ h0 ht
    (Filter.Eventually.of_forall (fun _ => mem_univ _)) hAi hEi
  simp only [setAverage_eq, real_volume_complex_ball b R hR, smul_eq_mul] at hj
  have hexp : (∫ z in ball b R, Real.exp (A z)) = ∫ z in ball b R, H z := integral_congr_ae hae
  rw [hexp] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (mul_nonneg Real.pi_pos.le (sq_nonneg R))
  have hn : Real.pi * R ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne')
  simpa only [← mul_assoc, mul_inv_cancel₀ hn, one_mul] using hmul

end HeatFlow
