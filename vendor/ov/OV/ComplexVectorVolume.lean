module

public import OV.FinitePiScaling

/-! # Complex vector Lebesgue measure is preserved by a unitary matrix -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp Finset
open scoped ENNReal

namespace OV.MatrixModel

noncomputable def isotropicComplexPDFReal (z : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-‖z‖^2 / 2)

theorem integrable_isotropicComplexPDFReal : Integrable isotropicComplexPDFReal := by
  have hp (z : ℂ) : 0 ≤ isotropicComplexPDFReal z := by unfold isotropicComplexPDFReal; positivity
  have he : ∫⁻ z : ℂ, ENNReal.ofReal (isotropicComplexPDFReal z) = 1 := by
    have h := congrArg (fun μ : Measure ℂ => μ Set.univ) stdGaussian_complex_density
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h
    exact h.symm
  refine ⟨(by unfold isotropicComplexPDFReal; fun_prop), ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hp)).mpr (by rw [he]; exact ENNReal.one_lt_top)

noncomputable def isotropicVectorPDF {N : ℕ} (v : Fin N → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ N * Real.exp (-(∑ i, ‖v i‖^2) / 2))

theorem isotropicVectorPDF_eq_product {N : ℕ} (v : Fin N → ℂ) :
    isotropicVectorPDF v = ENNReal.ofReal (∏ i, isotropicComplexPDFReal (v i)) := by
  unfold isotropicVectorPDF isotropicComplexPDFReal
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

theorem isotropicVectorGaussian_density (N : ℕ) :
    Measure.pi (fun _ : Fin N => stdGaussian ℂ) = (volume : Measure (Fin N → ℂ)).withDensity isotropicVectorPDF := by
  have h := OV.finitePi_withDensity (fun _ => (volume : Measure ℂ))
    (fun _ : Fin N => isotropicComplexPDFReal) (fun _ => integrable_isotropicComplexPDFReal)
    (fun _ z => by unfold isotropicComplexPDFReal; positivity)
  simp_rw [← isotropicVectorPDF_eq_product] at h
  have he : (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (isotropicComplexPDFReal z)) = stdGaussian ℂ :=
    stdGaussian_complex_density.symm
  simp_rw [he] at h
  exact h

theorem unitary_mulVec_sum_norm_sq {N : ℕ} (U : UnitaryMatrix N) (v : Fin N → ℂ) :
    (∑ i, ‖((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) i‖^2) = ∑ i, ‖v i‖^2 := by
  have h := congrArg (fun t : ℝ => t^2) (norm_unitary_mulVec_finite U (toLp 2 v))
  simpa only [EuclideanSpace.norm_sq_eq] using h

theorem isotropicVectorGaussian_unitary {N : ℕ} (U : UnitaryMatrix N) :
    (Measure.pi (fun _ : Fin N => stdGaussian ℂ)).map
      (fun v => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) = Measure.pi (fun _ : Fin N => stdGaussian ℂ) := by
  let e := MeasurableEquiv.toLp 2 (Fin N → ℂ)
  apply e.measurableEmbedding.map_injective
  have hm : Measurable (fun v : Fin N → ℂ => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) := by fun_prop
  rw [Measure.map_map e.measurable hm]
  have he : e ∘ (fun v => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) =
      finiteUnitaryVectorRealEquiv U ∘ e := rfl
  rw [he, ← Measure.map_map (finiteUnitaryVectorRealEquiv U).continuous.measurable e.measurable]
  change ((Measure.pi (fun _ : Fin N => stdGaussian ℂ)).map (toLp 2)).map _ =
    (Measure.pi (fun _ : Fin N => stdGaussian ℂ)).map (toLp 2)
  rw [stdGaussian_complex_pi_finite, stdGaussian_map]

theorem complexVectorVolume_unitary {N : ℕ} (U : UnitaryMatrix N) :
    (volume : Measure (Fin N → ℂ)).map (fun v => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) = volume := by
  let μ := Measure.pi (fun _ : Fin N => stdGaussian ℂ)
  have hm : Measurable (@isotropicVectorPDF N) := by unfold isotropicVectorPDF; fun_prop
  have hp (v : Fin N → ℂ) : 0 < isotropicVectorPDF v := by unfold isotropicVectorPDF; positivity
  have hr : (volume : Measure (Fin N → ℂ)) = μ.withDensity (fun v => (isotropicVectorPDF v)⁻¹) := by
    dsimp only [μ]
    rw [isotropicVectorGaussian_density]
    exact (withDensity_inv_same₀ hm.aemeasurable
      (Filter.Eventually.of_forall (fun v => (hp v).ne'))
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_ne_top))).symm
  let e : (Fin N → ℂ) ≃ᵐ (Fin N → ℂ) :=
    (Matrix.UnitaryGroup.toLinearEquiv U).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he (v : Fin N → ℂ) : e v = (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v := rfl
  have hq (v : Fin N → ℂ) : isotropicVectorPDF (e v) = isotropicVectorPDF v := by
    rw [he]
    unfold isotropicVectorPDF
    rw [unitary_mulVec_sum_norm_sq]
  have hinv : Measurable (fun v : Fin N → ℂ => (isotropicVectorPDF v)⁻¹) := hm.inv
  change (volume : Measure (Fin N → ℂ)).map e = _
  rw [hr, map_withDensity_equiv _ e hinv]
  have hμ : μ.map e = μ := isotropicVectorGaussian_unitary U
  rw [hμ]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  change (isotropicVectorPDF (e.symm v))⁻¹ = (isotropicVectorPDF v)⁻¹
  rw [← hq (e.symm v), e.apply_symm_apply]

end OV.MatrixModel
