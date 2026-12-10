module

public import HeatFlow.RTransformUniqueness
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace HeatFlow

/-- Every compactly supported real probability has the analytic R-transform
germ of the definition. This constructs the germ of a given measure. -/
theorem exists_hasRTransform_of_compact_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) : ∃ R : ℂ → ℂ, HasRTransform μ R := by
  let T := reciprocalCauchyTransform μ
  have hT : HasStrictDerivAt T 1 0 := hasStrictDerivAt_reciprocalCauchyTransform μ hμ
  have hT0 : T 0 = 0 := by simp [T, reciprocalCauchyTransform]
  have hTan : AnalyticAt ℂ T 0 := by
    have ha := (hasFPowerSeriesAt_compactCauchyMomentGenerating μ hμ).analyticAt
    unfold T reciprocalCauchyTransform
    fun_prop
  have hder : deriv T 0 = 1 := hT.hasDerivAt.deriv
  have hne : deriv T 0 ≠ 0 := by rw [hder]; exact one_ne_zero
  let hT' := hTan.hasStrictDerivAt
  let A := hT'.localInverse T (deriv T 0) 0 hne
  have hA0 : A 0 = 0 := by
    have h := (hT'.eventually_left_inverse hne).self_of_nhds
    change A (T 0) = 0 at h
    rwa [hT0] at h
  have hAd : HasStrictDerivAt A 1 0 := by
    have h : HasStrictDerivAt A ((deriv T 0)⁻¹) (T 0) := hT'.to_localInverse hne
    rwa [hder, inv_one, hT0] at h
  have hAan : AnalyticAt ℂ A 0 := by
    have h : AnalyticAt ℂ A (T 0) := hTan.analyticAt_localInverse hne
    rwa [hT0] at h
  have hright : ∀ᶠ w in 𝓝 (0 : ℂ), T (A w) = w := by
    have h : ∀ᶠ w in 𝓝 (T 0), T (A w) = w := hT'.eventually_right_inverse hne
    rwa [hT0] at h
  let D := dslope A 0
  have hD0 : D 0 = 1 := by
    simp only [D, dslope_same, hAd.hasDerivAt.deriv]
  have hD (w : ℂ) (hw : w ≠ 0) : D w = A w / w := by
    simp only [D, dslope_of_ne _ hw, slope_def_field, hA0, sub_zero]
  have hDan : AnalyticAt ℂ D 0 := hAan.dslope 0
  let E (w : ℂ) := (D w)⁻¹
  have hE0 : E 0 = 1 := by simp only [E, hD0, inv_one]
  have hEan : AnalyticAt ℂ E 0 := hDan.inv (hD0.symm ▸ one_ne_zero)
  let R := dslope E 0
  have hRan : AnalyticAt ℂ R 0 := hEan.dslope 0
  refine ⟨R, hRan, ?_⟩
  obtain ⟨M, hM⟩ := hμ.isBounded.subset_closedBall (0 : ℝ)
  let M' : ℝ := max M 1
  have hM' : 0 < M' := zero_lt_one.trans_le (le_max_right _ _)
  have hnorm (x : ℝ) (hx : x ∈ μ.support) : ‖x‖ ≤ M' := by
    have hx' : dist x 0 ≤ M := hM hx
    have hx'' : ‖x‖ ≤ M := by simpa only [dist_zero_right] using hx'
    exact hx''.trans (le_max_left _ _)
  have hDn : ∀ᶠ w in 𝓝 (0 : ℂ), D w ≠ 0 :=
    hDan.continuousAt.tendsto.eventually
      (isOpen_ne.mem_nhds (show D 0 ≠ 0 by rw [hD0]; exact one_ne_zero))
  have hsmall : ∀ᶠ w in 𝓝 (0 : ℂ), ‖A w‖ < (M')⁻¹ := by
    have hh : Tendsto A (𝓝 0) (𝓝 (A 0)) := hAan.continuousAt.tendsto
    rw [hA0] at hh
    have hm : ball (0 : ℂ) (M')⁻¹ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (inv_pos.mpr hM')
    simpa only [mem_ball, dist_zero_right] using hh.eventually hm
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 →
      (w⁻¹ + R w) ∉ Complex.ofReal '' μ.support ∧ cauchyTransform μ (w⁻¹ + R w) = w := by
    filter_upwards [hDn, hsmall, hright] with w hwD hwS hwT hw
    have hAn : A w ≠ 0 := by
      intro ha
      apply hwD
      rw [hD w hw, ha, zero_div]
    have hRw : R w = (E w - 1) / w := by
      simp only [R, dslope_of_ne _ hw, slope_def_field, hE0, sub_zero]
    have hi : w⁻¹ + R w = (A w)⁻¹ := by
      rw [hRw]
      change w⁻¹ + ((D w)⁻¹ - 1) / w = _
      rw [hD w hw, inv_div]
      field_simp
      ring
    rw [hi]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, hxe⟩
      have heq := congrArg norm hxe
      rw [Complex.norm_real, norm_inv] at heq
      have hn : 0 < ‖A w‖ := norm_pos_iff.mpr hAn
      have hlt : M' < ‖A w‖⁻¹ := by
        rw [← one_div]
        apply (lt_div_iff₀ hn).2
        rw [mul_comm]
        exact (lt_div_iff₀ hM').mp (by simpa only [one_div] using hwS)
      exact (lt_irrefl M') ((hlt.trans_eq heq.symm).trans_le (hnorm x hx))
    · rw [cauchyTransform_inv_eq_mul_compactGenerating μ hAn]
      exact hwT
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.mp he
  exact ⟨ε, hε, fun w hw hw' =>
    hε' w (by simpa only [mem_ball, dist_zero_right] using hw') (norm_pos_iff.mp hw)⟩

/-- The point mass at zero has the zero R-transform germ. -/
theorem hasRTransform_dirac_zero : HasRTransform (Measure.dirac (0 : ℝ)) (fun _ => 0) := by
  refine ⟨analyticAt_const, 1, zero_lt_one, ?_⟩
  intro w hw _
  have hn := norm_pos_iff.mp hw
  constructor
  · have hs : (Measure.dirac (0 : ℝ)).support ⊆ ({0} : Set ℝ) :=
      Measure.support_subset_of_isClosed isClosed_singleton (by simp)
    rintro ⟨x, hx, hxe⟩
    have hx0 : x = 0 := hs hx
    subst x
    simp at hxe
    exact hn hxe.symm
  · simp [cauchyTransform]

end HeatFlow
