module

public import HeatFlow.CompactCauchyMomentSeries
public import HeatFlow.CompactRealMomentDetermination
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace HeatFlow

/-- The reciprocal coordinate of a candidate analytic R-transform. -/
def rTransformReciprocalCoordinate (R : ℂ → ℂ) (w : ℂ) : ℂ := w / (1 + w * R w)

/-- The compact-law Cauchy transform in reciprocal coordinates, regular at zero. -/
def reciprocalCauchyTransform (μ : Measure ℝ) (w : ℂ) : ℂ :=
  w * compactCauchyMomentGenerating μ w

private theorem hasStrictDerivAt_rTransformReciprocalCoordinate {R : ℂ → ℂ}
    (hR : AnalyticAt ℂ R 0) : HasStrictDerivAt (rTransformReciprocalCoordinate R) 1 0 := by
  let f : ℂ → ℂ := fun z => z
  have hf : HasStrictDerivAt f 1 0 := hasStrictDerivAt_id 0
  have h := (hf.fun_mul hR.hasStrictDerivAt).const_add 1
  have h' := hf.fun_div h (show 1 + f 0 * R 0 ≠ 0 by simp [f])
  change HasStrictDerivAt (fun z : ℂ => z / (1 + z * R z)) 1 0
  convert h' using 1
  simp [f]

theorem hasStrictDerivAt_reciprocalCauchyTransform (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : IsCompact μ.support) :
    HasStrictDerivAt (reciprocalCauchyTransform μ) 1 0 := by
  have h := (hasFPowerSeriesAt_compactCauchyMomentGenerating μ hμ).analyticAt
  let f : ℂ → ℂ := fun z => z
  have hf : HasStrictDerivAt f 1 0 := hasStrictDerivAt_id 0
  change HasStrictDerivAt (fun z : ℂ => z * compactCauchyMomentGenerating μ z) 1 0
  convert hf.fun_mul h.hasStrictDerivAt using 1
  simp [f, compactCauchyMomentGenerating_zero]

private theorem eventually_rTransform_denominator_ne_zero {R : ℂ → ℂ} (hR : AnalyticAt ℂ R 0) :
    ∀ᶠ w in 𝓝 (0 : ℂ), 1 + w * R w ≠ 0 := by
  have hc : ContinuousAt (fun w : ℂ => 1 + w * R w) 0 :=
    continuousAt_const.add (continuousAt_id.mul hR.continuousAt)
  have hm : {z : ℂ | z ≠ 0} ∈ 𝓝 (1 + (0 : ℂ) * R 0) :=
    isOpen_ne.mem_nhds (by simp)
  exact hc.tendsto.eventually hm

/-- The punctured-disk inverse identity becomes an actual inverse
identity in a full neighborhood in reciprocal coordinates. -/
theorem HasRTransform.eventually_reciprocalCauchyTransform_comp
    {μ : Measure ℝ} {R : ℂ → ℂ} (hR : HasRTransform μ R) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      reciprocalCauchyTransform μ (rTransformReciprocalCoordinate R w) = w := by
  obtain ⟨hA, ε, hε, h⟩ := hR
  filter_upwards [ball_mem_nhds (0 : ℂ) hε, eventually_rTransform_denominator_ne_zero hA] with w hw hden
  by_cases hw0 : w = 0
  · simp [hw0, rTransformReciprocalCoordinate, reciprocalCauchyTransform]
  have hwε : ‖w‖ < ε := by simpa only [mem_ball, dist_zero_right] using hw
  have hcoord : rTransformReciprocalCoordinate R w ≠ 0 := div_ne_zero hw0 hden
  have hinv : (rTransformReciprocalCoordinate R w)⁻¹ = w⁻¹ + R w := by
    unfold rTransformReciprocalCoordinate
    rw [inv_div, add_div, one_div, mul_div_cancel_left₀ _ hw0]
  rw [reciprocalCauchyTransform, ← cauchyTransform_inv_eq_mul_compactGenerating μ hcoord, hinv]
  exact (h w (norm_pos_iff.mpr hw0) hwε).2

/-- A compact real probability has only one germ satisfying the
R-transform inverse identity. -/
theorem HasRTransform.eventuallyEq_of_same_measure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) {R S : ℂ → ℂ} (hR : HasRTransform μ R) (hS : HasRTransform μ S) :
    R =ᶠ[𝓝 0] S := by
  let T := reciprocalCauchyTransform μ
  let A := rTransformReciprocalCoordinate R
  let B := rTransformReciprocalCoordinate S
  have hT := hasStrictDerivAt_reciprocalCauchyTransform μ hμ
  let I := hT.localInverse T 1 0 (by simp : (1 : ℂ) ≠ 0)
  have hinv : ∀ᶠ z in 𝓝 (0 : ℂ), I (T z) = z := hT.eventually_left_inverse (by simp)
  have hA : Tendsto A (𝓝 0) (𝓝 0) := by
    simpa only [rTransformReciprocalCoordinate, zero_div] using
      (hasStrictDerivAt_rTransformReciprocalCoordinate hR.1).hasDerivAt.continuousAt.tendsto
  have hB : Tendsto B (𝓝 0) (𝓝 0) := by
    simpa only [rTransformReciprocalCoordinate, zero_div] using
      (hasStrictDerivAt_rTransformReciprocalCoordinate hS.1).hasDerivAt.continuousAt.tendsto
  have hRB : A =ᶠ[𝓝 0] B := by
    filter_upwards [hA.eventually hinv, hB.eventually hinv,
      hR.eventually_reciprocalCauchyTransform_comp, hS.eventually_reciprocalCauchyTransform_comp]
      with w ha hb hr hs
    exact ha.symm.trans ((congrArg I (hr.trans hs.symm)).trans hb)
  apply (hR.1.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hS.1.continuousAt).mp
  have hx : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hRB.filter_mono nhdsWithin_le_nhds, hx,
    (eventually_rTransform_denominator_ne_zero hR.1).filter_mono nhdsWithin_le_nhds,
    (eventually_rTransform_denominator_ne_zero hS.1).filter_mono nhdsWithin_le_nhds]
    with w hw hne hr hs
  have hz := (div_eq_div_iff hr hs).mp (show
    w / (1 + w * R w) = w / (1 + w * S w) from hw)
  exact mul_left_cancel₀ hne (add_left_cancel (mul_left_cancel₀ hne hz).symm)

/-- Two compact real probabilities with the same R-transform germ coincide. -/
theorem HasRTransform.measure_eq_of_eventuallyEq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    {R S : ℂ → ℂ} (hR : HasRTransform μ R) (hS : HasRTransform ν S) (he : R =ᶠ[𝓝 0] S) :
    μ = ν := by
  let A := rTransformReciprocalCoordinate R
  have hmap : map A (𝓝 0) = 𝓝 0 := by
    simpa only [rTransformReciprocalCoordinate, zero_div] using
      (hasStrictDerivAt_rTransformReciprocalCoordinate hR.1).map_nhds_eq (by simp)
  have ht : reciprocalCauchyTransform μ =ᶠ[𝓝 0] reciprocalCauchyTransform ν := by
    rw [← hmap]
    change ∀ᶠ w in 𝓝 (0 : ℂ), reciprocalCauchyTransform μ (A w) =
      reciprocalCauchyTransform ν (A w)
    filter_upwards [hR.eventually_reciprocalCauchyTransform_comp,
      hS.eventually_reciprocalCauchyTransform_comp, he] with w hr hs hew
    have haa : A w = rTransformReciprocalCoordinate S w := by
      simp only [A, rTransformReciprocalCoordinate, hew]
    exact hr.trans (haa ▸ hs).symm
  have hr : compactCauchyMomentGenerating μ =ᶠ[𝓝 0] compactCauchyMomentGenerating ν := by
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE _ _
    · have hx : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ≠ 0 := self_mem_nhdsWithin
      filter_upwards [ht.filter_mono nhdsWithin_le_nhds, hx] with w hw hne
      exact mul_left_cancel₀ hne hw
    · rw [compactCauchyMomentGenerating_zero, compactCauchyMomentGenerating_zero]
  have hm := compactCauchyMoment_eq_of_eventuallyEq μ ν hμ hν hr
  apply compactRealMeasure_eq_of_pow_moments hμ hν
  intro n
  apply Complex.ofReal_injective
  simpa only [compactCauchyMoment, ← integral_complex_ofReal, Complex.ofReal_pow] using congrFun hm n

/-- Uniqueness for the exact semicircle-addition relation. -/
theorem SemicircleAddition.probability_unique {μ₀ μ ν : Measure ℝ} {s : ℝ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : SemicircleAddition μ₀ s μ) (hν : SemicircleAddition μ₀ s ν) :
    μ = ν := by
  obtain ⟨h₀, hcμ, R₀, R, hR₀, hR, hsum⟩ := hμ
  obtain ⟨_, hcν, S₀, S, hS₀, hS, hsum'⟩ := hν
  have he : R₀ =ᶠ[𝓝 0] S₀ := hR₀.eventuallyEq_of_same_measure h₀ hS₀
  apply hR.measure_eq_of_eventuallyEq hcμ hcν hS
  filter_upwards [hsum, hsum', he] with w hr hs he'
  rw [hr, hs, he']

end HeatFlow
