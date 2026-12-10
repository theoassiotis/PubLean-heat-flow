module

public import HeatFlow.Semicircle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Logarithmic potentials of compactly supported real measures with bounded density.
The kernel uses Mathlib's `Real.log 0 = 0`; coincidences are removed only almost
 everywhere using the density domination. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal

namespace HeatFlow

/-- The real-line logarithmic kernel viewed from the complex plane. -/
def realLogKernel (z : ℂ) (x : ℝ) : ℝ := Real.log ‖z - (x : ℂ)‖

/-- Logarithmic potential, with the source's positive-logarithm convention. -/
def logPotential (μ : Measure ℝ) (z : ℂ) : ℝ := ∫ x, realLogKernel z x ∂μ

/-- The source cutoff `max (log |z-x|) (-T)`. -/
def logPotentialCutoff (μ : Measure ℝ) (T : ℝ) (z : ℂ) : ℝ :=
  ∫ x, max (realLogKernel z x) (-T) ∂μ

/-- A pointwise continuous representative of the cutoff away from real coincidences. -/
def regularizedRealLogKernel (T : ℝ) (z : ℂ) (x : ℝ) : ℝ :=
  Real.log (max ‖z - (x : ℂ)‖ (Real.exp (-T)))

theorem nullSingletonClass_of_le_smul_volume (μ : Measure ℝ) (C : ℝ)
    (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ)) : NullSingletonClass μ := by
  constructor
  intro x
  apply le_antisymm _ bot_le
  exact (hμ {x}).trans_eq (by simp)

theorem ae_complex_sub_ne_zero (μ : Measure ℝ) [NullSingletonClass μ] (z : ℂ) :
    ∀ᵐ (x : ℝ) ∂μ, z - (x : ℂ) ≠ 0 := by
  filter_upwards [μ.ae_ne z.re] with x hx hz
  have hh := congrArg Complex.re (sub_eq_zero.mp hz)
  exact hx (by simpa using hh.symm)

theorem realLogKernel_measurable (z : ℂ) : Measurable (realLogKernel z) := by
  unfold realLogKernel
  fun_prop

/-- Logarithmic singularities on the real line are Lebesgue integrable on every interval. -/
theorem intervalIntegrable_realLogKernel (z : ℂ) (a b : ℝ) :
    IntervalIntegrable (realLogKernel z) volume a b := by
  by_cases hi : z.im = 0
  · have hz : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
    rw [hz]
    have h := (intervalIntegral.intervalIntegrable_log' (a := z.re - a) (b := z.re - b)).comp_sub_left z.re
    simp only [sub_sub_cancel] at h
    change IntervalIntegrable (fun x : ℝ => Real.log ‖(z.re : ℂ) - (x : ℂ)‖) volume a b
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.log_abs] using h
  · apply Continuous.intervalIntegrable
    apply Continuous.log
    · fun_prop
    · intro x hzero
      have hh := congrArg Complex.im (sub_eq_zero.mp (norm_eq_zero.mp hzero))
      exact hi (by simpa using hh)

private theorem ae_mem_compact_interval (μ : Measure ℝ) (hK : IsCompact μ.support) :
    ∃ a b : ℝ, a ≤ b ∧ ∀ᵐ x ∂μ, x ∈ Icc a b := by
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  refine ⟨min a b, max a b, (min_le_max : min a b ≤ max a b), ?_⟩
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  exact hsupp.mono fun x hx => ⟨(min_le_left a b).trans (ha hx), (hb hx).trans (le_max_right a b)⟩

/-- Bounded Lebesgue density and compact support imply integrability of the actual log kernel. -/
theorem integrable_realLogKernel (μ : Measure ℝ) (hK : IsCompact μ.support)
    (C : ℝ) (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ)) (z : ℂ) :
    Integrable (realLogKernel z) μ := by
  obtain ⟨a, b, hab, hmem⟩ := ae_mem_compact_interval μ hK
  have hv : Integrable (realLogKernel z) (volume.restrict (Icc a b)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (intervalIntegrable_realLogKernel z a b)
  have hdom : μ.restrict (Icc a b) ≤ ENNReal.ofReal C • (volume : Measure ℝ).restrict (Icc a b) := by
    simpa only [Measure.restrict_smul] using Measure.restrict_mono_measure hμ (Icc a b)
  have hh := hv.of_measure_le_smul ENNReal.ofReal_ne_top hdom
  rwa [Measure.restrict_eq_self_of_ae_mem hmem] at hh

theorem continuous_regularizedRealLogKernel (T : ℝ) :
    Continuous (fun p : ℂ × ℝ => regularizedRealLogKernel T p.1 p.2) := by
  unfold regularizedRealLogKernel
  apply Continuous.log
  · fun_prop
  · intro p
    exact ne_of_gt ((Real.exp_pos (-T)).trans_le (le_max_right _ _))

theorem cutoff_eq_regularized_ae (μ : Measure ℝ) [NullSingletonClass μ] (T : ℝ) (z : ℂ) :
    (fun x => max (realLogKernel z x) (-T)) =ᵐ[μ] regularizedRealLogKernel T z := by
  filter_upwards [ae_complex_sub_ne_zero μ z] with x hx
  have hr : 0 < ‖z - (x : ℂ)‖ := norm_pos_iff.mpr hx
  unfold realLogKernel regularizedRealLogKernel
  by_cases hh : ‖z - (x : ℂ)‖ ≤ Real.exp (-T)
  · rw [max_eq_right hh, Real.log_exp, max_eq_right ((Real.log_le_iff_le_exp hr).mpr hh)]
  · have hh' := le_of_not_ge hh
    rw [max_eq_left hh', max_eq_left ((Real.le_log_iff_exp_le hr).mpr hh')]

private theorem integrable_continuous_of_isCompact_support (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) (f : ℝ → ℝ) (hf : Continuous f) : Integrable f μ := by
  have hh := hf.continuousOn.integrableOn_compact (μ := μ) hK
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at hh

/-- The requested cutoff is integrable, including the singular real-coincidence convention. -/
theorem integrable_logPotentialCutoffKernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (hK : IsCompact μ.support) (T : ℝ) (z : ℂ) :
    Integrable (fun x => max (realLogKernel z x) (-T)) μ := by
  apply Integrable.congr _ (cutoff_eq_regularized_ae μ T z).symm
  exact integrable_continuous_of_isCompact_support μ hK _
    ((continuous_regularizedRealLogKernel T).comp (continuous_const.prodMk continuous_id))

/-- The continuous representative has a continuous integral on the complex plane. -/
theorem continuous_integral_regularizedRealLogKernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) (T : ℝ) :
    Continuous (fun z : ℂ => ∫ x, regularizedRealLogKernel T z x ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro z₀
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ 1).prod hK).exists_bound_of_continuousOn
    (continuous_regularizedRealLogKernel T).continuousOn
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  apply continuousAt_of_dominated (bound := fun _ => M)
  · exact Eventually.of_forall fun z =>
      ((continuous_regularizedRealLogKernel T).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds z₀ zero_lt_one] with z hz
    exact hsupp.mono fun x hx => hM (z, x) ⟨hz, hx⟩
  · exact integrable_const M
  · exact ae_of_all _ fun x =>
      ((continuous_regularizedRealLogKernel T).comp
        (continuous_id.prodMk continuous_const)).continuousAt

/-- The source cutoff potential is continuous. Its kernel is replaced only almost everywhere
at real coincidences; no pointwise continuity at `Real.log 0` is claimed. -/
theorem continuous_logPotentialCutoff (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (hK : IsCompact μ.support) (T : ℝ) :
    Continuous (logPotentialCutoff μ T) := by
  have heq : logPotentialCutoff μ T =
      (fun z => ∫ x, regularizedRealLogKernel T z x ∂μ) := by
    funext z
    exact integral_congr_ae (cutoff_eq_regularized_ae μ T z)
  rw [heq]
  exact continuous_integral_regularizedRealLogKernel μ hK T

end HeatFlow
