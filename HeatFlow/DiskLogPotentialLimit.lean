module

public import HeatFlow.EllipticLogPotentialContinuity
public import HeatFlow.PolynomialDiskJensen

import Mathlib.Tactic.Linarith

/-! Shrinking-disk potentials converge under the actual integrable logarithmic kernel. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace HeatFlow

def smallDiskRadius (n : ℕ) : ℝ := (((n + 1 : ℕ) : ℝ))⁻¹

theorem smallDiskRadius_pos (n : ℕ) : 0 < smallDiskRadius n := by unfold smallDiskRadius; positivity

theorem smallDiskRadius_le_one (n : ℕ) : smallDiskRadius n ≤ 1 := by
  rw [smallDiskRadius, inv_eq_one_div]
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))

theorem tendsto_smallDiskRadius : Tendsto smallDiskRadius atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)

/-- A uniform integrable envelope for all shrinking disk potentials, away from their one pole. -/
theorem abs_diskLogPotential_le_abs_log_add_half (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (w : ℂ) (hw : w ≠ 0) : |diskLogPotential R w| ≤ |Real.log ‖w‖| + 1 / 2 := by
  rw [diskLogPotential_eq R hR w]
  by_cases hwR : ‖w‖ ≤ R
  · rw [ite_eq_left hwR]
    have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hlog := Real.log_le_log hwp hwR
    have hlogR := Real.log_nonpos hR.le hR1
    have hq : 0 ≤ ‖w‖ ^ 2 / (2 * R ^ 2) := by positivity
    have hqle : ‖w‖ ^ 2 / (2 * R ^ 2) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [norm_nonneg w]
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (Real.log ‖w‖), neg_abs_le (Real.log ‖w‖)]
  · rw [ite_eq_right hwR]
    linarith

/-- Shrinking disk averages converge under any finite nonatomic law with an actual log moment. -/
theorem tendsto_integral_diskLogPotential_smallDiskRadius
    (μ : Measure ℂ) [IsFiniteMeasure μ] [NullSingletonClass μ] (b : ℂ)
    (hlog : Integrable (fun w : ℂ => Real.log ‖w - b‖) μ) :
    Tendsto (fun n : ℕ => ∫ w, diskLogPotential (smallDiskRadius n) (w - b) ∂μ) atTop
      (𝓝 (∫ w, Real.log ‖w - b‖ ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun w : ℂ => |Real.log ‖w - b‖| + 1 / 2)
  · intro n
    exact ((continuous_diskLogPotential _ (smallDiskRadius_pos n)).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  · exact hlog.abs.add (integrable_const _)
  · intro n
    filter_upwards [μ.ae_ne b] with w hw
    exact abs_diskLogPotential_le_abs_log_add_half _ (smallDiskRadius_pos n)
      (smallDiskRadius_le_one n) _ (sub_ne_zero.mpr hw)
  · filter_upwards [μ.ae_ne b] with w hw
    have hpos : 0 < ‖w - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_smallDiskRadius.eventually (gt_mem_nhds hpos)] with n hn
    symm
    rw [diskLogPotential_eq _ (smallDiskRadius_pos n), ite_eq_right (not_le_of_gt hn)]

/-- The source ellipse law supplies the log moment and nonatomicity intrinsically. -/
theorem tendsto_integral_diskLogPotential_ellipticMeasure_one
    (c b : ℂ) (hc : ‖c‖ < 1) :
    Tendsto (fun n : ℕ => ∫ w, diskLogPotential (smallDiskRadius n) (w - b) ∂ellipticMeasure 1 c) atTop
      (𝓝 (ellipticLogPotential 1 c b)) := by
  have : IsProbabilityMeasure (ellipticMeasure 1 c) := ellipticMeasure_probability 1 c zero_lt_one hc
  have : NullSingletonClass (ellipticMeasure 1 c) := by
    constructor
    intro z
    unfold ellipticMeasure
    simp
  have hlog : Integrable (fun w : ℂ => Real.log ‖w - b‖) (ellipticMeasure 1 c) := by
    simpa only [norm_sub_rev] using integrable_log_ellipticMeasure 1 c b
  simpa only [ellipticLogPotential, norm_sub_rev] using
    tendsto_integral_diskLogPotential_smallDiskRadius (ellipticMeasure 1 c) b hlog

end HeatFlow
