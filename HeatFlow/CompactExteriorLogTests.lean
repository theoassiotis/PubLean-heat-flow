module

public import HeatFlow.CompactCauchyMomentSeries
public import HeatFlow.CompactRealMomentDetermination
public import HeatFlow.WeakConvergence
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace HeatFlow

/-- Exterior logarithmic tests differentiate to the real Cauchy kernel on the
right of a common support interval. -/
theorem hasDerivAt_integral_log_sub_of_ae_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R z : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (hz : R < z) :
    HasDerivAt (fun y : ℝ => ∫ x, Real.log (y - x) ∂μ)
      (∫ x, (z - x)⁻¹ ∂μ) z := by
  let b := (z + R) / 2
  have hb : R < b := by dsimp [b]; linarith
  have hbz : b < z := by dsimp [b]; linarith
  have hpos : ∀ y ∈ Ioi b, ∀ x ∈ Icc (-R) R, 0 < y - x := by
    intro y hy x hx
    exact sub_pos.mpr (hx.2.trans_lt (hb.trans (mem_Ioi.mp hy)))
  have hcompact : IntegrableOn (fun x : ℝ => Real.log (z - x)) (Icc (-R) R) μ := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro x hx
    exact ((Real.continuousAt_log (hpos z hbz x hx).ne').comp
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  have hi : Integrable (fun x : ℝ => Real.log (z - x)) μ := by
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hcompact
  have hm : ∀ᶠ y : ℝ in 𝓝 z, AEStronglyMeasurable (fun x : ℝ => Real.log (y - x)) μ := by
    filter_upwards with y
    exact (Real.measurable_log.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have h'm : AEStronglyMeasurable (fun x : ℝ => (z - x)⁻¹) μ :=
    ((measurable_const.sub measurable_id).inv).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y x => Real.log (y - x)) (F' := fun y x => (y - x)⁻¹)
    (bound := fun _ => (b - R)⁻¹) (Ioi_mem_nhds hbz) hm hi h'm
    ?_ (integrable_const _) ?_).2
  · filter_upwards [hμ] with x hx y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hpos y hy x hx).le)]
    apply inv_anti₀ (sub_pos.mpr hb)
    have hy' : b < y := hy
    linarith [hx.2]
  · filter_upwards [hμ] with x hx y hy
    simpa only [id_eq, one_div] using
      ((hasDerivAt_id y).sub_const x).log (hpos y hy x hx).ne'

private theorem cauchyTransform_ofReal_eq (μ : Measure ℝ) (z : ℝ) :
    cauchyTransform μ (z : ℂ) = ((∫ x, (z - x)⁻¹ ∂μ : ℝ) : ℂ) := by
  simp only [cauchyTransform, ← integral_complex_ofReal, Complex.ofReal_inv, Complex.ofReal_sub]

private theorem compact_support_of_ae_mem_Icc (μ : Measure ℝ)
    {R : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) : IsCompact μ.support :=
  isCompact_Icc.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed isClosed_Icc hμ)

/-- Right exterior logarithmic tests determine a probability carried by a
closed bounded interval, via the Cauchy germ and its ordinary moments. -/
theorem compactRealMeasure_eq_of_exterior_log_tests {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {R : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (hν : ∀ᵐ x ∂ν, x ∈ Icc (-R) R)
    (h : ∀ z > R, (∫ x, Real.log (z - x) ∂μ) = ∫ x, Real.log (z - x) ∂ν) :
    μ = ν := by
  have hg (z : ℝ) (hz : R < z) : cauchyTransform μ (z : ℂ) = cauchyTransform ν (z : ℂ) := by
    have he : (fun y : ℝ => ∫ x, Real.log (y - x) ∂μ) =ᶠ[𝓝 z]
        (fun y : ℝ => ∫ x, Real.log (y - x) ∂ν) :=
      (show ∀ᶠ y in 𝓝 z, y ∈ Ioi R from Ioi_mem_nhds hz).mono fun y hy => h y hy
    rw [cauchyTransform_ofReal_eq, cauchyTransform_ofReal_eq]
    congr 1
    exact (he.hasDerivAt_iff.mp (hasDerivAt_integral_log_sub_of_ae_mem_Icc μ hμ hz)).unique
      (hasDerivAt_integral_log_sub_of_ae_mem_Icc ν hν hz)
  have hcμ := compact_support_of_ae_mem_Icc μ hμ
  have hcν := compact_support_of_ae_mem_Icc ν hν
  have ha := (hasFPowerSeriesAt_compactCauchyMomentGenerating μ hcμ).analyticAt
  have hb := (hasFPowerSeriesAt_compactCauchyMomentGenerating ν hcν).analyticAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ),
      compactCauchyMomentGenerating μ w = compactCauchyMomentGenerating ν w := by
    intro hne
    obtain ⟨ε, hε, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hne
    let B : ℝ := max R 1
    have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
    let t : ℝ := min ε B⁻¹ / 2
    have ht : 0 < t := div_pos (lt_min hε (inv_pos.mpr hB)) (by norm_num)
    have htε : t < ε := by
      dsimp [t]
      have hm := min_le_left ε B⁻¹
      linarith
    have htB : t < B⁻¹ := by
      dsimp [t]
      have hm := min_le_right ε B⁻¹
      linarith [inv_pos.mpr hB]
    have hRt : R < t⁻¹ := by
      apply (le_max_left R 1).trans_lt
      rw [← one_div] at htB ⊢
      apply (lt_div_iff₀ ht).2
      rw [mul_comm]
      exact (lt_div_iff₀ hB).1 htB
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hmem : (t : ℂ) ∈ ball (0 : ℂ) ε ∩ ({0} : Set ℂ)ᶜ := by
      refine ⟨?_, htc⟩
      simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
        using htε
    have hG := hg t⁻¹ hRt
    rw [Complex.ofReal_inv, cauchyTransform_inv_eq_mul_compactGenerating μ htc,
      cauchyTransform_inv_eq_mul_compactGenerating ν htc] at hG
    exact hball hmem (mul_left_cancel₀ htc hG)
  have hm := compactCauchyMoment_eq_of_eventuallyEq μ ν hcμ hcν
    ((ha.frequently_eq_iff_eventually_eq hb).1 hfreq)
  apply compactRealMeasure_eq_of_pow_moments hcμ hcν
  intro n
  apply Complex.ofReal_injective
  simpa only [compactCauchyMoment, ← integral_complex_ofReal, Complex.ofReal_pow] using congrFun hm n

private theorem ae_mem_interval_map (R : ℝ) (σ : ProbabilityMeasure (Icc (-R) R : Set ℝ)) :
    ∀ᵐ x ∂(σ : Measure (Icc (-R) R : Set ℝ)).map Subtype.val, x ∈ Icc (-R) R :=
  (ae_map_iff continuous_subtype_val.measurable.aemeasurable isClosed_Icc.measurableSet).2
    (ae_of_all _ fun x => x.property)

private def intervalProbability (R : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) : ProbabilityMeasure (Icc (-R) R : Set ℝ) :=
  ⟨μ.comap Subtype.val,
    (MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet).isProbabilityMeasure_comap
      (by simpa only [Subtype.range_coe] using hμ)⟩

private theorem map_intervalProbability (R : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) :
    (intervalProbability R μ hμ : Measure (Icc (-R) R : Set ℝ)).map Subtype.val = μ := by
  change (μ.comap Subtype.val).map _ = _
  rw [map_comap_subtype_coe isClosed_Icc.measurableSet, Measure.restrict_eq_self_of_ae_mem hμ]

/-- Convergence of all right exterior logarithmic tests implies weak convergence
of probabilities carried by a common compact interval. -/
theorem weakly_of_exterior_log_tests {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)] {R : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R)
    (hν : ∀ n, ∀ᵐ x ∂ν n, x ∈ Icc (-R) R)
    (ht : ∀ z > R, Tendsto (fun n => ∫ x, Real.log (z - x) ∂ν n) atTop
      (𝓝 (∫ x, Real.log (z - x) ∂μ))) :
    Weakly atTop ν μ := by
  let I : Set ℝ := Icc (-R) R
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let ρ (n : ℕ) : ProbabilityMeasure I := intervalProbability R (ν n) (hν n)
  let ρ₀ : ProbabilityMeasure I := intervalProbability R μ hμ
  let e : I → ℝ := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet
  have hρ (n : ℕ) : (ρ n : Measure I).map e = ν n := map_intervalProbability R _ _
  have hρ₀ : (ρ₀ : Measure I).map e = μ := map_intervalProbability R _ _
  have hlim : Tendsto ρ atTop (𝓝 ρ₀) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro σ hσ
    apply ProbabilityMeasure.toMeasure_injective
    apply he.map_injective
    let τ := (σ : Measure I).map e
    let : IsProbabilityMeasure τ := inferInstanceAs (IsProbabilityMeasure ((σ : Measure I).map e))
    rw [hρ₀]
    change τ = μ
    refine compactRealMeasure_eq_of_exterior_log_tests (ae_mem_interval_map R σ) hμ ?_
    intro z hz
    have hsub : Continuous (fun x : I => z - (x : ℝ)) :=
      continuous_const.sub continuous_subtype_val
    let f : C(I, ℝ) := ⟨fun x => Real.log (z - (x : ℝ)),
      hsub.log fun x => (sub_pos.mpr (x.property.2.trans_lt hz)).ne'⟩
    let F (η : ProbabilityMeasure I) : ℝ := ∫ x, f x ∂η
    have hF : Continuous F := ProbabilityMeasure.continuous_integral_continuousMap f
    have hm (η : ProbabilityMeasure I) :
        F η = ∫ x, Real.log (z - x) ∂((η : Measure I).map e) := by
      rw [he.integral_map]
      rfl
    have ht' : Tendsto (F ∘ ρ) atTop (𝓝 (F ρ₀)) := by
      change Tendsto (fun n => F (ρ n)) atTop (𝓝 (F ρ₀))
      simpa only [hm, hρ, hρ₀] using ht z hz
    obtain ⟨U, hU, hUt⟩ := mapClusterPt_iff_ultrafilter.mp hσ
    have hf := tendsto_nhds_unique (hF.continuousAt.tendsto.comp hUt) (ht'.mono_left hU)
    rw [hm, hm, hρ₀] at hf
    exact hf
  have hw := (weakly_iff_tendsto_probabilityMeasure atTop ρ ρ₀).2 hlim
  have hm := hw.map (g := e) continuous_subtype_val
  simpa only [hρ, hρ₀] using hm

end HeatFlow
