module

public import HeatFlow.DiskLogPotentialLimit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Actual averages of a continuous function over shrinking planar disks. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Metric Filter
open scoped Topology

namespace HeatFlow

/-- Continuous functions are recovered by their actual normalized area averages over shrinking disks. -/
theorem tendsto_diskAverage_continuous (f : ℂ → ℝ) (hf : Continuous f) (b : ℂ) :
    Tendsto (fun n : ℕ => (Real.pi * smallDiskRadius n ^ 2)⁻¹ *
      ∫ z in ball b (smallDiskRadius n), f z) atTop (𝓝 (f b)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
  filter_upwards [tendsto_smallDiskRadius.eventually (gt_mem_nhds hδ)] with n hn
  let r := smallDiskRadius n
  have hr : 0 < r := smallDiskRadius_pos n
  have hi : IntegrableOn f (ball b r) volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall b r)).mono_set ball_subset_closedBall
  have hc (a : ℝ) : IntegrableOn (fun _ : ℂ => a) (ball b r) volume :=
    (continuous_const.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall b r)).mono_set
      ball_subset_closedBall
  have hdi : IntegrableOn (fun z : ℂ => f z - f b) (ball b r) volume := hi.sub (hc _)
  have hbd : ∀ z ∈ ball b r, ‖f z - f b‖ ≤ ε / 2 := by
    intro z hz
    have hh := hδf ((mem_ball.mp hz).trans hn)
    simpa only [Real.dist_eq, Real.norm_eq_abs] using hh.le
  have hmono := setIntegral_mono_on hdi.norm (hc (ε / 2)) measurableSet_ball hbd
  rw [setIntegral_const, smul_eq_mul, real_volume_complex_ball b r hr] at hmono
  have htriangle := norm_integral_le_integral_norm (μ := volume.restrict (ball b r)) (fun z : ℂ => f z - f b)
  have hnarea : Real.pi * r ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hr.ne')
  have he : (Real.pi * r ^ 2)⁻¹ * (∫ z in ball b r, f z) - f b =
      (Real.pi * r ^ 2)⁻¹ * ∫ z in ball b r, f z - f b := by
    rw [integral_sub hi (hc _), setIntegral_const, smul_eq_mul, real_volume_complex_ball b r hr]
    field_simp
  have hraw := mul_le_mul_of_nonneg_left (htriangle.trans hmono)
    (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg r)))
  have habs : |(Real.pi * r ^ 2)⁻¹ * (∫ z in ball b r, f z - f b)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg r)))]
    simpa only [Real.norm_eq_abs, ← mul_assoc, inv_mul_cancel₀ hnarea, one_mul] using hraw
  rw [← he] at habs
  exact habs.trans_lt (by linarith)

end HeatFlow
