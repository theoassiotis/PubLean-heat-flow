module

public import HeatFlow.PolynomialDiskPotentialAverage
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Polynomial Metric

namespace HeatFlow

/-- The disk average dominates the logarithm at every point away from the pole. -/
theorem log_norm_le_diskLogPotential (R : ℝ) (hR : 0 < R) {w : ℂ} (hw : w ≠ 0) :
    Real.log ‖w‖ ≤ diskLogPotential R w := by
  rw [diskLogPotential_eq R hR w]
  by_cases h : ‖w‖ ≤ R
  · rw [ite_eq_left h]
    have hw' := norm_pos_iff.mpr hw
    have hlog := Real.log_le_sub_one_of_pos (pow_pos (div_pos hw' hR) 2)
    rw [Real.log_pow, Real.log_div hw'.ne' hR.ne', div_pow] at hlog
    rw [show ‖w‖ ^ 2 / (2 * R ^ 2) = (‖w‖ ^ 2 / R ^ 2) / 2 by
      rw [div_mul_eq_div_div_swap]]
    linarith
  · rw [ite_eq_right h]

/-- The normalized logarithmic polynomial satisfies the disk submean inequality
at nonroots. At roots the finite representative uses Lean's `Real.log 0 = 0`. -/
theorem polynomialLogPotential_le_diskAverage (N : Size) {p : Polynomial ℂ} (hp : p.Monic)
    {b : ℂ} (hb : p.eval b ≠ 0) (R : ℝ) (hR : 0 < R) :
    polynomialLogPotential N p b ≤
      (Real.pi * R ^ 2)⁻¹ * (∫ z in ball b R, polynomialLogPotential N p z) := by
  rw [polynomialLogPotential_diskAverage_eq_zeroMeasure N hp b R hR, integral_real_zeroMeasure,
    polynomialLogPotential, log_norm_eval_eq_rootLogSum hp hb, rootLogSum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Multiset.sum_map_le_sum_map
  intro w hw
  have hwb : w - b ≠ 0 := by
    intro h
    exact hb ((sub_eq_zero.mp h) ▸ (Polynomial.mem_roots hp.ne_zero).mp hw)
  rw [norm_sub_rev b w]
  exact log_norm_le_diskLogPotential R hR hwb

private def radialDiskPotential (R r : ℝ) : ℝ :=
  Real.log (max R r) - 1 / 2 + (min R r) ^ 2 / (2 * R ^ 2)

private theorem radialDiskPotential_sub_bounds (R : ℝ) (hR : 0 < R) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    0 ≤ radialDiskPotential R s - radialDiskPotential R r ∧
      radialDiskPotential R s - radialDiskPotential R r ≤ (s - r) / R := by
  have hden : 0 < 2 * R ^ 2 := by positivity
  have hinner (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
      0 ≤ radialDiskPotential R b - radialDiskPotential R a ∧
        radialDiskPotential R b - radialDiskPotential R a ≤ (b - a) / R := by
    have haR := hab.trans hb
    simp only [radialDiskPotential, max_eq_left haR, max_eq_left hb, min_eq_right haR, min_eq_right hb]
    have he : (Real.log R - 1 / 2 + b ^ 2 / (2 * R ^ 2)) -
        (Real.log R - 1 / 2 + a ^ 2 / (2 * R ^ 2)) =
        (b - a) * (b + a) / (2 * R ^ 2) := by ring
    rw [he]
    have hba := sub_nonneg.mpr hab
    refine ⟨div_nonneg (mul_nonneg hba (add_nonneg (ha.trans hab) ha)) hden.le, ?_⟩
    apply (div_le_div_iff₀ hden hR).2
    calc
      (b - a) * (b + a) * R ≤ (b - a) * (2 * R) * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hba) hR.le
      _ = (b - a) * (2 * R ^ 2) := by ring
  have houter (a b : ℝ) (ha : R ≤ a) (hab : a ≤ b) :
      0 ≤ radialDiskPotential R b - radialDiskPotential R a ∧
        radialDiskPotential R b - radialDiskPotential R a ≤ (b - a) / R := by
    have hb := ha.trans hab
    simp only [radialDiskPotential, max_eq_right ha, max_eq_right hb, min_eq_left ha, min_eq_left hb]
    have he : (Real.log b - 1 / 2 + R ^ 2 / (2 * R ^ 2)) -
        (Real.log a - 1 / 2 + R ^ 2 / (2 * R ^ 2)) = Real.log b - Real.log a := by ring
    rw [he]
    have hap := hR.trans_le ha
    have hbp := hap.trans_le hab
    refine ⟨sub_nonneg.mpr (Real.log_le_log hap hab), ?_⟩
    have hlog := Real.log_le_sub_one_of_pos (div_pos hbp hap)
    rw [Real.log_div hbp.ne' hap.ne', show b / a - 1 = (b - a) / a by
      rw [sub_div, div_self hap.ne']] at hlog
    exact hlog.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hR ha)
  by_cases hsR : s ≤ R
  · exact hinner r s hr hrs hsR
  · by_cases hRr : R ≤ r
    · exact houter r s hRr hrs
    · have hlow := hinner r R hr (le_of_not_ge hRr) le_rfl
      have hhigh := houter R s le_rfl (le_of_not_ge hsR)
      refine ⟨by linarith [hlow.1, hhigh.1], ?_⟩
      calc
        _ = (radialDiskPotential R s - radialDiskPotential R R) +
            (radialDiskPotential R R - radialDiskPotential R r) := by ring
        _ ≤ (s - R) / R + (R - r) / R := add_le_add hhigh.2 hlow.2
        _ = (s - r) / R := by ring

/-- The planar disk potential is globally Lipschitz with constant `1/R`. -/
theorem abs_diskLogPotential_sub_le_distance_div (R : ℝ) (hR : 0 < R) (w z : ℂ) :
    |diskLogPotential R w - diskLogPotential R z| ≤ dist w z / R := by
  have hrad (a : ℂ) : diskLogPotential R a = radialDiskPotential R ‖a‖ :=
    diskLogPotential_eq_log_max_min R hR a
  rw [hrad, hrad]
  have habs : |‖w‖ - ‖z‖| ≤ dist w z := by
    simpa only [dist_eq_norm] using abs_norm_sub_norm_le w z
  refine le_trans ?_ (div_le_div_of_nonneg_right habs hR.le)
  rcases le_total ‖z‖ ‖w‖ with hz | hw
  · have h := radialDiskPotential_sub_bounds R hR (norm_nonneg z) hz
    rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr hz)]
    exact h.2
  · have h := radialDiskPotential_sub_bounds R hR (norm_nonneg w) hw
    rw [abs_sub_comm (radialDiskPotential R ‖w‖), abs_sub_comm ‖w‖,
      abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr hw)]
    exact h.2

theorem lipschitzWith_diskLogPotential (R : ℝ) (hR : 0 < R) :
    LipschitzWith ⟨R⁻¹, inv_nonneg.mpr hR.le⟩ (diskLogPotential R) := by
  apply LipschitzWith.of_dist_le_mul
  intro w z
  rw [Real.dist_eq]
  change |diskLogPotential R w - diskLogPotential R z| ≤ R⁻¹ * dist w z
  simpa only [div_eq_mul_inv, mul_comm] using abs_diskLogPotential_sub_le_distance_div R hR w z

/-- For monic polynomials of degree `N`, normalized disk averages have the same
Lipschitz constant `1/R`, uniformly in all coefficients and zeros. -/
theorem lipschitzWith_polynomialLogPotential_diskAverage (N : Size) {p : Polynomial ℂ}
    (hp : p.Monic) (hdegree : p.natDegree = (N : ℕ)) (R : ℝ) (hR : 0 < R) :
    LipschitzWith ⟨R⁻¹, inv_nonneg.mpr hR.le⟩
      (fun b : ℂ => (Real.pi * R ^ 2)⁻¹ * ∫ z in ball b R, polynomialLogPotential N p z) := by
  let μ := zeroMeasure N p
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_zeroMeasure N p hdegree
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [polynomialLogPotential_diskAverage_eq_zeroMeasure N hp _ R hR, Real.dist_eq]
  let fa := fun w : ℂ => diskLogPotential R (w - a)
  let fb := fun w : ℂ => diskLogPotential R (w - b)
  have ha : Integrable fa μ := integrable_real_zeroMeasure N p fa
  have hb : Integrable fb μ := integrable_real_zeroMeasure N p fb
  change |(∫ w, fa w ∂μ) - (∫ w, fb w ∂μ)| ≤ R⁻¹ * dist a b
  rw [← integral_sub ha hb, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ w, ‖fa w - fb w‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _w : ℂ, R⁻¹ * dist a b ∂μ := by
      apply integral_mono (ha.sub hb).norm (integrable_const _)
      intro w
      have h := (lipschitzWith_diskLogPotential R hR).dist_le_mul (w - a) (w - b)
      have hd : dist (w - a) (w - b) = dist a b := by
        simp only [dist_eq_norm, show w - a - (w - b) = -(a - b) by ring, norm_neg]
      rw [hd] at h
      exact h
    _ = _ := by simp

end HeatFlow
