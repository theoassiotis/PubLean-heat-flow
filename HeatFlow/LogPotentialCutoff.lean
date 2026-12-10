module

public import HeatFlow.LogPotential
public import Mathlib.Topology.UniformSpace.UniformApproximation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The explicit uniform logarithmic-cutoff error estimate for bounded real density.
The one-dimensional singular envelope is compared only away from one real point. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal

namespace HeatFlow

/-- A nonnegative one-dimensional envelope for logarithmic cutoff errors. -/
def logDeficitEnvelope (T y : ℝ) : ℝ :=
  (Icc (-Real.exp (-T)) (Real.exp (-T))).indicator
    (fun t => max 0 (-T - Real.log |t|)) y

theorem logDeficitEnvelope_nonneg (T y : ℝ) : 0 ≤ logDeficitEnvelope T y := by
  unfold logDeficitEnvelope
  by_cases hy : y ∈ Icc (-Real.exp (-T)) (Real.exp (-T))
  · rw [Set.indicator_of_mem hy]
    exact le_max_left _ _
  · rw [Set.indicator_of_notMem hy]

theorem integrable_logDeficitEnvelope (T : ℝ) : Integrable (logDeficitEnvelope T) volume := by
  have hlog : IntegrableOn (fun y : ℝ => Real.log |y|)
      (Icc (-Real.exp (-T)) (Real.exp (-T))) volume := by
    simpa only [Real.log_abs] using
      (intervalIntegrable_iff_integrableOn_Icc_of_le
        (neg_le_self (Real.exp_pos (-T)).le)).mp
        (intervalIntegral.intervalIntegrable_log' (a := -Real.exp (-T)) (b := Real.exp (-T)))
  have haff : IntegrableOn (fun y : ℝ => -T - Real.log |y|)
      (Icc (-Real.exp (-T)) (Real.exp (-T))) volume :=
    continuous_const.integrableOn_Icc.sub hlog
  have hmax : IntegrableOn (fun y : ℝ => max 0 (-T - Real.log |y|))
      (Icc (-Real.exp (-T)) (Real.exp (-T))) volume := by
    exact (Integrable.pos_part haff).congr (ae_of_all _ fun y => max_comm _ _)
  exact hmax.integrable_indicator measurableSet_Icc

/-- The envelope has total Lebesgue integral `2 exp(-T)`. -/
theorem integral_logDeficitEnvelope (T : ℝ) :
    (∫ y, logDeficitEnvelope T y) = 2 * Real.exp (-T) := by
  unfold logDeficitEnvelope
  rw [integral_indicator measurableSet_Icc]
  have heq : (fun y : ℝ => max 0 (-T - Real.log |y|)) =ᵐ[
      volume.restrict (Icc (-Real.exp (-T)) (Real.exp (-T)))]
      (fun y => -T - Real.log |y|) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0)] with y hy hy0
    have ha : 0 < |y| := abs_pos.mpr hy0
    have hlog : Real.log |y| ≤ -T :=
      (Real.log_le_iff_le_exp ha).mpr (abs_le.mpr hy)
    exact max_eq_right (by linarith)
  rw [integral_congr_ae heq]
  simp only [Real.log_abs]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self (Real.exp_pos (-T)).le),
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const, integral_log, Real.log_neg_eq_log, Real.log_exp]
  simp only [smul_eq_mul]
  ring

private theorem max_log_sub_le (T a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    max (Real.log b) (-T) - Real.log b ≤ max 0 (-T - Real.log a) := by
  have hlog := Real.log_le_log ha hab
  by_cases hh : -T ≤ Real.log b
  · rw [max_eq_left hh, sub_self]
    exact le_max_left _ _
  · rw [max_eq_right (le_of_not_ge hh)]
    exact (sub_le_sub_left hlog (-T)).trans (le_max_right _ _)

/-- The real projection bounds the complex cutoff deficit away from its single exceptional point. -/
theorem cutoff_sub_log_le_envelope (T : ℝ) (z : ℂ) (x : ℝ) (hx : x ≠ z.re) :
    max (realLogKernel z x) (-T) - realLogKernel z x ≤ logDeficitEnvelope T (z.re - x) := by
  have ha : 0 < |z.re - x| := abs_pos.mpr (sub_ne_zero.mpr hx.symm)
  have hproj : |z.re - x| ≤ ‖z - (x : ℂ)‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (x : ℂ))
  have hb : 0 < ‖z - (x : ℂ)‖ := ha.trans_le hproj
  by_cases hy : z.re - x ∈ Icc (-Real.exp (-T)) (Real.exp (-T))
  · rw [logDeficitEnvelope, Set.indicator_of_mem hy]
    exact max_log_sub_le T _ _ ha hproj
  · rw [logDeficitEnvelope, Set.indicator_of_notMem hy]
    have hgt : Real.exp (-T) < |z.re - x| := lt_of_not_ge (by simpa only [abs_le, mem_Icc] using hy)
    have hlog : -T ≤ Real.log ‖z - (x : ℂ)‖ :=
      (Real.le_log_iff_exp_le hb).mpr (hgt.le.trans hproj)
    rw [realLogKernel, max_eq_left hlog, sub_self]

/-- Uniform cutoff error for bounded real density. In fact the estimate holds for all real `T`. -/
theorem logPotentialCutoff_error (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) (C : ℝ) (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ)) (T : ℝ) (z : ℂ) :
    0 ≤ logPotentialCutoff μ T z - logPotential μ z ∧
      logPotentialCutoff μ T z - logPotential μ z ≤ 2 * C * Real.exp (-T) := by
  have : NullSingletonClass μ := nullSingletonClass_of_le_smul_volume μ C hμ
  have hcut := integrable_logPotentialCutoffKernel μ hK T z
  have hlog := integrable_realLogKernel μ hK C hμ z
  have henv : Integrable (fun x : ℝ => logDeficitEnvelope T (z.re - x)) volume :=
    (integrable_logDeficitEnvelope T).comp_sub_left z.re
  have henvμ := henv.of_measure_le_smul ENNReal.ofReal_ne_top hμ
  have henvν := henv.smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top
  rw [logPotentialCutoff, logPotential, ← integral_sub hcut hlog]
  constructor
  · exact integral_nonneg fun x => sub_nonneg.mpr (le_max_left _ _)
  · calc
      _ ≤ ∫ x, logDeficitEnvelope T (z.re - x) ∂μ :=
        integral_mono_ae (hcut.sub hlog) henvμ
          ((μ.ae_ne z.re).mono fun x hx => cutoff_sub_log_le_envelope T z x hx)
      _ ≤ ∫ x, logDeficitEnvelope T (z.re - x) ∂(ENNReal.ofReal C • (volume : Measure ℝ)) :=
        integral_mono_measure hμ (ae_of_all _ fun x => logDeficitEnvelope_nonneg T (z.re - x)) henvν
      _ = C * (2 * Real.exp (-T)) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul,
          integral_sub_left_eq_self (logDeficitEnvelope T) volume z.re, integral_logDeficitEnvelope]
      _ = 2 * C * Real.exp (-T) := by ring

theorem dist_logPotentialCutoff_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) (C : ℝ) (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ)) (T : ℝ) (z : ℂ) :
    dist (logPotential μ z) (logPotentialCutoff μ T z) ≤ 2 * C * Real.exp (-T) := by
  have he := logPotentialCutoff_error μ hK C hC hμ T z
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg he.1]
  exact he.2

/-- The source cutoffs converge uniformly over the entire complex plane. -/
theorem tendstoUniformly_logPotentialCutoff (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) (C : ℝ) (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ)) :
    TendstoUniformly (fun T : ℝ => logPotentialCutoff μ T) (logPotential μ) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hlim : Tendsto (fun T : ℝ => 2 * C * Real.exp (-T)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * C)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with T hT z
  exact (dist_logPotentialCutoff_le μ hK C hC hμ T z).trans_lt hT

/-- Bounded real density and compact support imply a continuous logarithmic potential. -/
theorem continuous_logPotential (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) (C : ℝ) (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ)) : Continuous (logPotential μ) := by
  have : NullSingletonClass μ := nullSingletonClass_of_le_smul_volume μ C hμ
  exact (tendstoUniformly_logPotentialCutoff μ hK C hC hμ).continuous
    (Eventually.of_forall (fun T => continuous_logPotentialCutoff μ hK T)).frequently

/-- Integrability of the actual logarithmic kernel for the positive-variance semicircle. -/
theorem integrable_realLogKernel_semicircle (s : ℝ) (hs : 0 < s) (z : ℂ) :
    Integrable (realLogKernel z) (semicircleMeasure s) := by
  have hK : IsCompact (semicircleMeasure s).support := by
    rw [support_semicircleMeasure s hs]
    exact isCompact_Icc
  exact integrable_realLogKernel (semicircleMeasure s) hK
    (1 / (Real.pi * Real.sqrt s)) (semicircleMeasure_le_smul_volume s hs) z

/-- In particular, the exact semicircle potential is continuous. -/
theorem continuous_logPotential_semicircle (s : ℝ) (hs : 0 < s) :
    Continuous (logPotential (semicircleMeasure s)) := by
  have : IsProbabilityMeasure (semicircleMeasure s) := semicircleMeasure_probability s hs
  have hK : IsCompact (semicircleMeasure s).support := by
    rw [support_semicircleMeasure s hs]
    exact isCompact_Icc
  exact continuous_logPotential (semicircleMeasure s) hK
    (1 / (Real.pi * Real.sqrt s)) (by positivity) (semicircleMeasure_le_smul_volume s hs)

end HeatFlow
