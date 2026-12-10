module

public import HeatFlow.Definitions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Metric FormalMultilinearSeries
open scoped NNReal ENNReal Topology BigOperators

namespace HeatFlow

/-- The Cauchy transform divided by its leading reciprocal factor, regular at zero. -/
def compactCauchyMomentGenerating (μ : Measure ℝ) (w : ℂ) : ℂ :=
  ∫ x : ℝ, (1 - w * (x : ℂ))⁻¹ ∂μ

/-- The actual ordinary moments of a compact real measure, viewed over ℂ. -/
def compactCauchyMoment (μ : Measure ℝ) (n : ℕ) : ℂ :=
  ∫ x : ℝ, (x : ℂ) ^ n ∂μ

theorem compactCauchyMomentGenerating_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    compactCauchyMomentGenerating μ 0 = 1 := by
  simp [compactCauchyMomentGenerating]

theorem cauchyTransform_inv_eq_mul_compactGenerating (μ : Measure ℝ)
    {w : ℂ} (hw : w ≠ 0) :
    cauchyTransform μ w⁻¹ = w * compactCauchyMomentGenerating μ w := by
  unfold cauchyTransform compactCauchyMomentGenerating
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he : w⁻¹ - (x : ℂ) = (1 - w * (x : ℂ)) * w⁻¹ := by
    field_simp
  rw [he, mul_inv_rev, inv_inv]

private theorem compactCauchyMoment_norm_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖x‖ ≤ M) (n : ℕ) :
    ‖compactCauchyMoment μ n‖ ≤ M ^ n := by
  have he : ∀ᵐ x : ℝ ∂μ, ‖(x : ℂ) ^ n‖ ≤ M ^ n := hM.mono fun x hx => by
    rw [norm_pow, Complex.norm_real]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  have h := norm_integral_le_of_norm_le_const he
  simpa [compactCauchyMoment, Measure.real] using h

private theorem summable_pow_cauchyMoment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖x‖ ≤ M) (hM0 : 0 < M)
    {w : ℂ} (hw : ‖w‖ * M < 1) :
    Summable (fun n => compactCauchyMoment μ n * w ^ n) := by
  have ht : 0 ≤ ‖w‖ * M := mul_nonneg (norm_nonneg w) hM0.le
  have hn : ‖‖w‖ * M‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ht]
    exact hw
  have hgeom := (hasSum_geometric_of_norm_lt_one hn).summable
  exact Summable.of_norm_bounded hgeom fun n => by
    rw [norm_mul, norm_pow, mul_pow, mul_comm (‖w‖ ^ n)]
    exact mul_le_mul_of_nonneg_right (compactCauchyMoment_norm_le μ hM n) (by positivity)

/-- Geometric moment series for the actual reciprocal Cauchy kernel on its
strict disk of convergence. Domination is supplied by the common support bound. -/
theorem hasSum_compactCauchyMomentGenerating (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖x‖ ≤ M) (hM0 : 0 < M) {w : ℂ} (hw : ‖w‖ * M < 1) :
    HasSum (fun n => compactCauchyMoment μ n * w ^ n) (compactCauchyMomentGenerating μ w) := by
  let t := ‖w‖ * M
  have ht0 : 0 ≤ t := mul_nonneg (norm_nonneg w) hM0.le
  have ht : t < 1 := hw
  let S (m : ℕ) (x : ℝ) : ℂ := ∑ n ∈ Finset.range m, (w * (x : ℂ)) ^ n
  have hgeom := hasSum_geometric_of_norm_lt_one (ξ := t)
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg ht0] using ht)
  have hInt : Tendsto (fun m : ℕ => ∫ x, S m x ∂μ) atTop
      (𝓝 (compactCauchyMomentGenerating μ w)) := by
    apply tendsto_integral_of_dominated_convergence (F := S) (fun _ => (1 - t)⁻¹)
    · intro m
      have hc : Continuous (S m) := by dsimp only [S]; fun_prop
      exact hc.aestronglyMeasurable
    · exact integrable_const _
    · intro m
      filter_upwards [hM] with x hx
      have ht' : ‖w * (x : ℂ)‖ ≤ t := by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      calc
        _ ≤ ∑ n ∈ Finset.range m, ‖w * (x : ℂ)‖ ^ n := by
          simpa only [S, norm_pow] using norm_sum_le (Finset.range m) (fun n => (w * (x : ℂ)) ^ n)
        _ ≤ ∑ n ∈ Finset.range m, t ^ n :=
          Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ht' _
        _ ≤ _ := hgeom.tsum_eq ▸ hgeom.summable.sum_le_tsum _ (fun _ _ => by positivity)
    · filter_upwards [hM] with x hx
      have ht' : ‖w * (x : ℂ)‖ < 1 := by
        rw [norm_mul, Complex.norm_real]
        exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_lt ht
      exact (hasSum_geometric_of_norm_lt_one ht').tendsto_sum_nat
  have he (m : ℕ) :
      (∫ x, S m x ∂μ) = ∑ n ∈ Finset.range m, compactCauchyMoment μ n * w ^ n := by
    change (∫ x : ℝ, ∑ n ∈ Finset.range m, (w * (x : ℂ)) ^ n ∂μ) = _
    simp_rw [mul_pow, mul_comm (w ^ _)]
    rw [integral_finsetSum]
    · simp_rw [integral_mul_const, compactCauchyMoment]
    · intro n _
      have hh : Integrable (fun x : ℝ => (x : ℂ) ^ n) μ := by
        apply (integrable_const (M ^ n)).mono' (by fun_prop)
        filter_upwards [hM] with x hx
        rw [norm_pow, Complex.norm_real]
        exact pow_le_pow_left₀ (norm_nonneg _) hx _
      exact hh.mul_const _
  simp_rw [he] at hInt
  have hs := (summable_pow_cauchyMoment μ hM hM0 hw).hasSum
  exact tendsto_nhds_unique hs.tendsto_sum_nat hInt ▸ hs

/-- The genuine analytic germ at zero is determined by the measure's ordinary moments. -/
theorem hasFPowerSeriesAt_compactCauchyMomentGenerating (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) :
    HasFPowerSeriesAt (compactCauchyMomentGenerating μ)
      (FormalMultilinearSeries.ofScalars ℂ (compactCauchyMoment μ)) 0 := by
  obtain ⟨R, hR⟩ := hμ.isBounded.subset_closedBall (0 : ℝ)
  let M := max R 1
  have hM0 : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hs : ∀ᵐ x : ℝ ∂μ, x ∈ μ.support := μ.support_mem_ae
  have hM : ∀ᵐ x ∂μ, ‖x‖ ≤ M := hs.mono fun x hx => by
    have h : dist x 0 ≤ R := hR hx
    have hn : ‖x‖ ≤ R := by simpa only [dist_zero_right] using h
    exact hn.trans (le_max_left _ _)
  let r : ℝ≥0 := ⟨M⁻¹, inv_nonneg.mpr hM0.le⟩
  refine ⟨(r : ℝ≥0∞), ?_, by exact_mod_cast (inv_pos.mpr hM0), ?_⟩
  · apply le_radius_of_bound _ 1
    intro n
    rw [FormalMultilinearSeries.ofScalars, norm_smul, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one]
    change ‖compactCauchyMoment μ n‖ * M⁻¹ ^ n ≤ 1
    calc
      _ ≤ M ^ n * M⁻¹ ^ n :=
        mul_le_mul_of_nonneg_right (compactCauchyMoment_norm_le μ hM n) (by positivity)
      _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hM0.ne', one_pow]
  · intro w hw
    have hw' : ‖w‖ < M⁻¹ := by
      rw [mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal] at hw
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hM0)).mp hw
    have hw'' : ‖w‖ < 1 / M := by simpa only [one_div] using hw'
    have h := hasSum_compactCauchyMomentGenerating μ hM hM0 ((lt_div_iff₀ hM0).mp hw'')
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using h

/-- Equality of the reciprocal Cauchy germs forces equality of every ordinary moment. -/
theorem compactCauchyMoment_eq_of_eventuallyEq (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (h : compactCauchyMomentGenerating μ =ᶠ[𝓝 0] compactCauchyMomentGenerating ν) :
    compactCauchyMoment μ = compactCauchyMoment ν := by
  have hp := hasFPowerSeriesAt_compactCauchyMomentGenerating μ hμ
  have hq := hasFPowerSeriesAt_compactCauchyMomentGenerating ν hν
  exact ofScalars_series_injective ℂ ℂ (hp.eq_formalMultilinearSeries_of_eventually hq h)

end HeatFlow
