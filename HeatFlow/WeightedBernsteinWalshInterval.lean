module

public import HeatFlow.WeightedBernsteinWalshMaximum
public import HeatFlow.WeightedIntervalOutlierControl

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace HeatFlow

/-- The weighted supremum on a real interval containing the probability
support is at least one for every monic polynomial of its normalized degree. -/
theorem one_le_weightedArcsinePolynomialSup (R : ℝ) (hR : 0 < R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (hU : Continuous (logPotential μ))
    (N : Size) {p : Polynomial ℂ} (hp : p.Monic) (hd : p.natDegree = (N : ℕ)) :
    1 ≤ weightedArcsinePolynomialSup R (logPotential μ) (N : ℕ) p := by
  let α := complexArcsineMeasure R
  let : IsProbabilityMeasure α := complexArcsineMeasure_probability R hR
  let F := weightedPolynomialModulus μ (N : ℕ) p
  let A := weightedArcsinePolynomialSup R (logPotential μ) (N : ℕ) p
  change 1 ≤ A
  by_contra hA
  have hA₁ : A < 1 := lt_of_not_ge hA
  let b := (max 0 A + 1) / 2
  have hb0 : 0 < b := by dsimp [b]; linarith [le_max_left 0 A]
  have hb1 : b < 1 := by dsimp [b]; linarith [max_lt zero_lt_one hA₁]
  have hAb : A ≤ b := by dsimp [b]; linarith [le_max_right 0 A, max_lt zero_lt_one hA₁]
  have hsupp : ∀ᵐ x ∂α, x ∈ arcsineInterval R :=
    mem_ae_iff.mpr (complexArcsineMeasure_compl_interval R)
  have hsup (z : ℂ) (hz : z ∈ arcsineInterval R) : F z ≤ A :=
    le_csSup ((isCompact_arcsineInterval R).bddAbove_image
      (continuous_weightedPolynomialModulus μ hU (N : ℕ) p).continuousOn)
      (mem_image_of_mem F hz)
  have hN : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
  have hxlog : ∀ᵐ z ∂α,
      polynomialLogPotential N p z - logPotential μ z ≤ ((N : ℕ) : ℝ)⁻¹ * Real.log b := by
    filter_upwards [hsupp, ae_polynomial_eval_ne_zero_complexArcsine R p hp.ne_zero] with z hz hne
    have hpos : 0 < ‖p.eval z‖ := norm_pos_iff.mpr hne
    have hFpos : 0 < F z := mul_pos hpos (Real.exp_pos _)
    have hl := Real.log_le_log hFpos ((hsup z hz).trans hAb)
    have he : ((N : ℕ) : ℝ)⁻¹ * Real.log (F z) =
        polynomialLogPotential N p z - logPotential μ z := by
      change ((N : ℕ) : ℝ)⁻¹ * Real.log
        (‖p.eval z‖ * Real.exp (-((N : ℕ) : ℝ) * logPotential μ z)) = _
      rw [Real.log_mul hpos.ne' (Real.exp_ne_zero _), Real.log_exp, polynomialLogPotential]
      field_simp
      rw [sub_eq_add_neg]
    exact he ▸ mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hN.le)
  have hUi : Integrable (logPotential μ) α := by
    have hh := hU.continuousOn.integrableOn_compact (μ := α) (isCompact_arcsineInterval R)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at hh
  obtain ⟨hpI, hpM⟩ := integral_polynomialLogPotential_complexArcsine R hR N p hp hd
  have hcal := integral_logPotential_complexArcsine R hR μ hμ
  have hc := integral_mono_ae (hpI.sub hUi) (integrable_const _) hxlog
  change (∫ z, polynomialLogPotential N p z - logPotential μ z ∂α) ≤
    ∫ _ : ℂ, ((N : ℕ) : ℝ)⁻¹ * Real.log b ∂α at hc
  rw [integral_sub hpI hUi, hpM, hcal, integral_const, probReal_univ, one_smul] at hc
  have hnon : 0 ≤ ∫ z, arcsineLogExcess R z ∂zeroMeasure N p :=
    integral_nonneg (arcsineLogExcess_nonneg R hR)
  have hneg : ((N : ℕ) : ℝ)⁻¹ * Real.log b < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr hN) (Real.log_neg hb0 hb1)
  linarith

/-- Exact weighted Bernstein–Walsh estimate using the interval supremum. -/
theorem weightedPolynomialModulus_le_weightedArcsinePolynomialSup
    (R : ℝ) (hR : 0 < R) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (hU : Continuous (logPotential μ))
    (N : Size) {p : Polynomial ℂ} (hp : p.Monic) (hd : p.natDegree = (N : ℕ)) (z : ℂ) :
    weightedPolynomialModulus μ (N : ℕ) p z ≤
      weightedArcsinePolynomialSup R (logPotential μ) (N : ℕ) p := by
  have hs := Measure.support_subset_of_isClosed isClosed_Icc hμ
  have hmc : IsCompact μ.support := isCompact_Icc.of_isClosed_subset Measure.isClosed_support hs
  have h := weightedPolynomialModulus_le_max_one_sup μ hmc hU (N : ℕ) hp hd (arcsineInterval R)
    (isCompact_arcsineInterval R) (fun x hx => ⟨x, hs hx, rfl⟩) z
  change weightedPolynomialModulus μ (N : ℕ) p z ≤
    max 1 (weightedArcsinePolynomialSup R (logPotential μ) (N : ℕ) p) at h
  rwa [max_eq_right (one_le_weightedArcsinePolynomialSup R hR μ hμ hU N hp hd)] at h

end HeatFlow
