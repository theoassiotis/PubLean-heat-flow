module

public import HeatFlow.PolynomialDiskMean
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact planar disk average of one logarithmic pole, including boundary cases. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Real Set Metric
open scoped Topology

namespace HeatFlow

/-- The root logarithm's circle mean is log of the larger radius/distance. -/
theorem circleAverage_log_norm_sub_eq_log_max (w : ℂ) (r : ℝ) (hr : 0 < r) :
    circleAverage (fun z : ℂ => Real.log ‖z - w‖) 0 r = Real.log (max r ‖w‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne']
  simp only [zero_sub, norm_neg]
  rw [Real.posLog_eq_log_max_one (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg w))]
  rw [← Real.log_mul hr.ne' (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))]
  congr 1
  rw [mul_max_of_nonneg 1 _ hr.le, mul_one, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

private theorem integral_zero_mul_log (b : ℝ) (hb : 0 ≤ b) :
    (∫ r in 0..b, r * Real.log r) = b ^ 2 * Real.log b / 2 - b ^ 2 / 4 := by
  rcases hb.eq_or_lt with h | h
  · subst b; simp
  · rw [intervalIntegral.integral_of_le h.le, integral_Ioc_eq_integral_Ioo]
    exact integral_radial_mul_log b h

/-- Exact radial integration of the logarithm of the maximum. -/
theorem integral_radial_log_max (a R : ℝ) (ha : 0 ≤ a) (hR : 0 < R) :
    (∫ r in Ioo 0 R, r * Real.log (max r a)) =
      if a ≤ R then R ^ 2 * Real.log R / 2 - R ^ 2 / 4 + a ^ 2 / 4
      else R ^ 2 * Real.log a / 2 := by
  by_cases ha0 : a = 0
  · subst a
    rw [ite_eq_left hR.le]
    have he : (∫ r in Ioo 0 R, r * Real.log (max r 0)) = ∫ r in Ioo 0 R, r * Real.log r := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      change r * Real.log (max r 0) = r * Real.log r
      rw [max_eq_left hr.1.le]
    rw [he, integral_radial_mul_log R hR]
    simp
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hcont : Continuous (fun r : ℝ => r * Real.log (max r a)) :=
    continuous_id.mul ((continuous_id.max continuous_const).log
      (fun r => (hap.trans_le (le_max_right r a)).ne'))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  by_cases haR : a ≤ R
  · rw [ite_eq_left haR]
    have hlow : (∫ r in 0..a, r * Real.log (max r a)) = a ^ 2 * Real.log a / 2 := by
      calc
        _ = ∫ r in 0..a, r * Real.log a := by
          apply intervalIntegral.integral_congr
          intro r hr
          rw [uIcc_of_le hap.le] at hr
          change r * Real.log (max r a) = r * Real.log a
          rw [max_eq_right hr.2]
        _ = _ := by rw [intervalIntegral.integral_mul_const, integral_id]; ring
    have hhigh : (∫ r in a..R, r * Real.log (max r a)) = ∫ r in a..R, r * Real.log r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le haR] at hr
      change r * Real.log (max r a) = r * Real.log r
      rw [max_eq_left hr.1]
    have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a R)
    have hbase := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (Real.continuous_mul_log.intervalIntegrable 0 a) (Real.continuous_mul_log.intervalIntegrable a R)
    rw [hlow, hhigh] at hs
    rw [integral_zero_mul_log a hap.le, integral_zero_mul_log R hR.le] at hbase
    linarith
  · rw [ite_eq_right haR]
    calc
      _ = ∫ r in 0..R, r * Real.log a := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hR.le] at hr
        change r * Real.log (max r a) = r * Real.log a
        rw [max_eq_right (hr.2.trans (le_of_not_ge haR))]
      _ = _ := by rw [intervalIntegral.integral_mul_const, integral_id]; ring

/-- The actual normalized planar disk average of a logarithmic pole. -/
def diskLogPotential (R : ℝ) (w : ℂ) : ℝ :=
  (Real.pi * R ^ 2)⁻¹ * ∫ z in ball (0 : ℂ) R, Real.log ‖z - w‖

/-- Exact single-root disk average used in the paper's proof of Eq. (23). -/
theorem diskLogPotential_eq (R : ℝ) (hR : 0 < R) (w : ℂ) :
    diskLogPotential R w = if ‖w‖ ≤ R then
      Real.log R - 1 / 2 + ‖w‖ ^ 2 / (2 * R ^ 2) else Real.log ‖w‖ := by
  have hf : Measurable (fun z : ℂ => Real.log ‖z - w‖) :=
    Real.measurable_log.comp (continuous_id.sub continuous_const).norm.measurable
  have hint : IntegrableOn (fun z : ℂ => Real.log ‖z - w‖) (ball 0 R) volume :=
    ((locallyIntegrable_log_norm_sub_complex w).integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  rw [diskLogPotential, integral_ball_zero_eq_circleAverage hf hint]
  have he : (∫ r in Ioo 0 R, 2 * Real.pi * r * circleAverage (fun z : ℂ => Real.log ‖z - w‖) 0 r) =
      2 * Real.pi * ∫ r in Ioo 0 R, r * Real.log (max r ‖w‖) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    change 2 * Real.pi * r * circleAverage (fun z : ℂ => Real.log ‖z - w‖) 0 r =
      2 * Real.pi * (r * Real.log (max r ‖w‖))
    rw [circleAverage_log_norm_sub_eq_log_max w r hr.1]
    ring
  rw [he, integral_radial_log_max ‖w‖ R (norm_nonneg w) hR]
  split_ifs <;> field_simp
  ring

/-- A continuous closed expression for the actual disk logarithmic potential. -/
theorem diskLogPotential_eq_log_max_min (R : ℝ) (hR : 0 < R) (w : ℂ) :
    diskLogPotential R w = Real.log (max R ‖w‖) - 1 / 2 +
      (min R ‖w‖) ^ 2 / (2 * R ^ 2) := by
  rw [diskLogPotential_eq R hR w]
  by_cases hw : ‖w‖ ≤ R
  · rw [ite_eq_left hw, max_eq_left hw, min_eq_right hw]
  · rw [ite_eq_right hw, max_eq_right (le_of_not_ge hw), min_eq_left (le_of_not_ge hw)]
    field_simp
    ring

/-- Disk averaging removes the logarithmic singularity, yielding a continuous potential. -/
theorem continuous_diskLogPotential (R : ℝ) (hR : 0 < R) : Continuous (diskLogPotential R) := by
  have he : diskLogPotential R = fun w : ℂ => Real.log (max R ‖w‖) - 1 / 2 +
      (min R ‖w‖) ^ 2 / (2 * R ^ 2) := funext (diskLogPotential_eq_log_max_min R hR)
  rw [he]
  exact (((continuous_const.max continuous_norm).log
    (fun w => (hR.trans_le (le_max_left R ‖w‖)).ne')).sub continuous_const).add
      (((continuous_const.min continuous_norm).pow 2).div_const _)

/-- The actual disk potential has the uniform lower bound needed for Portmanteau. -/
theorem diskLogPotential_ge (R : ℝ) (hR : 0 < R) (w : ℂ) :
    Real.log R - 1 / 2 ≤ diskLogPotential R w := by
  rw [diskLogPotential_eq_log_max_min R hR w]
  have hlog := Real.log_le_log hR (le_max_left R ‖w‖)
  have hnonneg : 0 ≤ (min R ‖w‖) ^ 2 / (2 * R ^ 2) := by positivity
  linarith

end HeatFlow
