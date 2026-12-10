module

public import HeatFlow.LogPotentialCutoff
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lipschitz regularized logarithms and an explicit conditional transport bound.
Only the continuous representative `log(max(norm, exp(-T)))` is asserted to be
Lipschitz; the source's max-log kernel differs at real coincidences. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal

namespace HeatFlow

private theorem log_sub_log_le_div (r a b : ℝ) (hr : 0 < r) (hra : r ≤ a) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ (b - a) / r := by
  have ha : 0 < a := hr.trans_le hra
  have hb : 0 < b := ha.trans_le hab
  calc
    _ = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
    _ ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    _ = (b - a) / a := by field_simp
    _ ≤ (b - a) / r := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hr hra

/-- The logarithm is `1/r`-Lipschitz above a positive lower cutoff. -/
theorem abs_log_sub_log_le (r a b : ℝ) (hr : 0 < r) (hra : r ≤ a) (hrb : r ≤ b) :
    |Real.log a - Real.log b| ≤ r⁻¹ * |a - b| := by
  rcases le_total a b with hab | hba
  · have hlog := Real.log_le_log (hr.trans_le hra) hab
    rw [abs_sub_comm (Real.log a) (Real.log b), abs_of_nonneg (sub_nonneg.mpr hlog),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    simpa only [div_eq_mul_inv, mul_comm] using log_sub_log_le_div r a b hr hra hab
  · have hlog := Real.log_le_log (hr.trans_le hrb) hba
    rw [abs_of_nonneg (sub_nonneg.mpr hlog), abs_of_nonneg (sub_nonneg.mpr hba)]
    simpa only [div_eq_mul_inv, mul_comm] using log_sub_log_le_div r b a hr hrb hba

/-- The continuous regularized kernel is globally `exp(T)`-Lipschitz in its real argument. -/
theorem regularizedRealLogKernel_lipschitz (T : ℝ) (z : ℂ) :
    LipschitzWith ⟨Real.exp T, (Real.exp_pos T).le⟩ (regularizedRealLogKernel T z) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro y y'
  change |Real.log (max ‖z - (y : ℂ)‖ (Real.exp (-T))) -
      Real.log (max ‖z - (y' : ℂ)‖ (Real.exp (-T)))| ≤ Real.exp T * |y - y'|
  have hmax : |max ‖z - (y : ℂ)‖ (Real.exp (-T)) -
      max ‖z - (y' : ℂ)‖ (Real.exp (-T))| ≤
      |‖z - (y : ℂ)‖ - ‖z - (y' : ℂ)‖| := by
    simpa only [id_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.id.max_const (Real.exp (-T))).dist_le_mul
        ‖z - (y : ℂ)‖ ‖z - (y' : ℂ)‖
  have hnorm : |‖z - (y : ℂ)‖ - ‖z - (y' : ℂ)‖| ≤ |y - y'| := by
    calc
      _ ≤ ‖(z - (y : ℂ)) - (z - (y' : ℂ))‖ := abs_norm_sub_norm_le _ _
      _ = |y - y'| := by
        rw [show (z - (y : ℂ)) - (z - (y' : ℂ)) = ((y' - y : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  calc
    _ ≤ (Real.exp (-T))⁻¹ *
        |max ‖z - (y : ℂ)‖ (Real.exp (-T)) - max ‖z - (y' : ℂ)‖ (Real.exp (-T))| :=
      abs_log_sub_log_le _ _ _ (Real.exp_pos (-T)) (le_max_right _ _) (le_max_right _ _)
    _ ≤ (Real.exp (-T))⁻¹ * |y - y'| :=
      mul_le_mul_of_nonneg_left (hmax.trans hnorm) (by positivity)
    _ = Real.exp T * |y - y'| := by rw [Real.exp_neg, inv_inv]

/-- A finite first moment gives integrability of the regularized kernel by its Lipschitz growth. -/
theorem integrable_regularizedRealLogKernel_of_firstMoment (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hfirst : Integrable (fun x : ℝ => x) ν) (T : ℝ) (z : ℂ) :
    Integrable (regularizedRealLogKernel T z) ν := by
  let f := regularizedRealLogKernel T z
  have hlip := regularizedRealLogKernel_lipschitz T z
  have hbound (y : ℝ) : ‖f y‖ ≤ ‖f 0‖ + Real.exp T * ‖y‖ := by
    have hh : |f y - f 0| ≤ Real.exp T * |y| := by
      have hh := hlip.dist_le_mul y 0
      simp only [Real.dist_eq, sub_zero] at hh
      exact hh
    simp only [Real.norm_eq_abs]
    calc
      |f y| ≤ |f y - f 0| + |f 0| := by
        simpa only [sub_add_cancel] using abs_add_le (f y - f 0) (f 0)
      _ ≤ Real.exp T * |y| + |f 0| := add_le_add hh le_rfl
      _ = |f 0| + Real.exp T * |y| := add_comm _ _
  have hb : Integrable (fun y : ℝ => ‖f 0‖ + Real.exp T * ‖y‖) ν :=
    (integrable_const _).add (hfirst.norm.const_mul _)
  exact hb.mono' hlip.continuous.aestronglyMeasurable (ae_of_all _ hbound)

/-- Explicit transport hypothesis for integrable Lipschitz tests. Identifying `d`
with any particular distance is a separate obligation. -/
def LipschitzIntegralTransportBound (μ ν : Measure ℝ) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ (K : ℝ≥0) (f : ℝ → ℝ), LipschitzWith K f → Integrable f μ → Integrable f ν →
    |(∫ x, f x ∂ν) - ∫ x, f x ∂μ| ≤ (K : ℝ) * d

/-- The source regularized-log bound, conditional only on the displayed transport input.
Integrability of the test under `ν` is derived from its first moment. -/
theorem integral_regularizedLog_le_logPotential (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hK : IsCompact μ.support)
    (C : ℝ) (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (d : ℝ) (htransport : LipschitzIntegralTransportBound μ ν d)
    (hfirst : Integrable (fun x : ℝ => x) ν) (T : ℝ) (z : ℂ) :
    (∫ y, regularizedRealLogKernel T z y ∂ν) ≤
      logPotential μ z + Real.exp T * d + 2 * C * Real.exp (-T) := by
  have : NullSingletonClass μ := nullSingletonClass_of_le_smul_volume μ C hμ
  have hFμ : Integrable (regularizedRealLogKernel T z) μ :=
    (integrable_logPotentialCutoffKernel μ hK T z).congr (cutoff_eq_regularized_ae μ T z)
  have hFν := integrable_regularizedRealLogKernel_of_firstMoment ν hfirst T z
  have htr := htransport.2 ⟨Real.exp T, (Real.exp_pos T).le⟩
    (regularizedRealLogKernel T z) (regularizedRealLogKernel_lipschitz T z) hFμ hFν
  have heq : (∫ y, regularizedRealLogKernel T z y ∂μ) = logPotentialCutoff μ T z :=
    (integral_congr_ae (cutoff_eq_regularized_ae μ T z)).symm
  rw [heq] at htr
  have hh : (∫ y, regularizedRealLogKernel T z y ∂ν) - logPotentialCutoff μ T z ≤
      Real.exp T * d := (le_abs_self _).trans htr
  have he := (logPotentialCutoff_error μ hK C hC hμ T z).2
  linarith

end HeatFlow
