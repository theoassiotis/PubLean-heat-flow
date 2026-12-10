module

public import OV.Theorem31

/-! # Uniqueness of matrix realisation and pure-boundary convergence -/

@[expose] public section

open Matrix MeasureTheory Filter Set
open scoped Topology

namespace OV
open MatrixModel

theorem matrixRealisesLP_law_unique {M : ProbabilityMeasure InfiniteHermitian}
    {ρ σ : ProbabilityMeasure LaguerrePolya} (hρ : MatrixRealisesLP M ρ) (hσ : MatrixRealisesLP M σ) :
    ρ = σ := by
  obtain ⟨F, _, hF, hcF⟩ := hρ
  obtain ⟨G, _, hG, hcG⟩ := hσ
  have he : F =ᵐ[(M : Measure InfiniteHermitian)] G := by
    filter_upwards [hcF, hcG] with A ha hb
    apply Subtype.ext
    ext z
    exact tendsto_nhds_unique
      ((ha {z} isCompact_singleton).tendsto_at (mem_singleton z))
      ((hb {z} isCompact_singleton).tendsto_at (mem_singleton z))
  rw [← hF, ← hG]
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_congr he

noncomputable def invariantMatrixLawEquivLP (B : Orbital.BoundaryTheorems 1 zero_lt_one) :
    {M : ProbabilityMeasure InfiniteHermitian // InfiniteInvariant (M : Measure InfiniteHermitian)} ≃
      ProbabilityMeasure LaguerrePolya := matrixArrayEquiv.trans (coherentLawEquivLP B)

/-- **Proposition 4.8, matrix assertion**, in the stronger form valid for every
LP law. The only external input is the AN boundary interface. -/
theorem proposition_4_8_matrix (B : Orbital.BoundaryTheorems 1 zero_lt_one)
    (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃! M : ProbabilityMeasure InfiniteHermitian,
      InfiniteInvariant (M : Measure InfiniteHermitian) ∧ MatrixRealisesLP M ρ := by
  obtain ⟨M, hi, hF⟩ := theorem_3_1_realisation B ρ
  refine ⟨M, ⟨hi, hF⟩, ?_⟩
  intro Q hQ
  have hMlaw := matrixRealisesLP_law_unique hF (theorem_3_1_limitLaw B M hi)
  have hQlaw := matrixRealisesLP_law_unique hQ.2 (theorem_3_1_limitLaw B Q hQ.1)
  have he : invariantMatrixLawEquivLP B ⟨Q, hQ.1⟩ = invariantMatrixLawEquivLP B ⟨M, hi⟩ :=
    hQlaw.symm.trans hMlaw
  exact congrArg Subtype.val ((invariantMatrixLawEquivLP B).injective he)

namespace MatrixModel

/-- The invariant matrix law whose AN boundary parameter is deterministically
omega. Identification with the explicit Gaussian/rank-one equation (8) is a
separate model theorem, not an assumption in this definition. -/
noncomputable def pureBoundaryMatrixLaw (B : Orbital.BoundaryTheorems 1 zero_lt_one) (ω : Parameters) :
    ProbabilityMeasure InfiniteHermitian :=
  matrixFromArray (B.mixtureLaw (diracProba ω)) (B.mixtureLaw_coherent (diracProba ω))

theorem pureBoundaryMatrixLaw_invariant (B : Orbital.BoundaryTheorems 1 zero_lt_one) (ω : Parameters) :
    InfiniteInvariant (pureBoundaryMatrixLaw B ω : Measure InfiniteHermitian) :=
  matrixFromArray_invariant _ _

theorem pureBoundaryMatrixLaw_boundaryLaw (B : Orbital.BoundaryTheorems 1 zero_lt_one) (ω : Parameters) :
    matrixBoundaryLaw B (pureBoundaryMatrixLaw B ω) (pureBoundaryMatrixLaw_invariant B ω) = diracProba ω := by
  have hm : (pureBoundaryMatrixLaw B ω).map cornerArray = B.mixtureLaw (diracProba ω) :=
    matrixFromArray_cornerArray _ _
  have he : (⟨(pureBoundaryMatrixLaw B ω).map cornerArray,
      invariant_cornerArray_coherent _ (pureBoundaryMatrixLaw_invariant B ω)⟩ :
        {Q : ProbabilityMeasure InterlacingArray // Orbital.CoherentArrayLaw 1 zero_lt_one Q}) =
      ⟨B.mixtureLaw (diracProba ω), B.mixtureLaw_coherent (diracProba ω)⟩ := Subtype.ext hm
  change B.lawEquiv.symm _ = diracProba ω
  rw [he]
  exact B.boundaryLaw_mixtureLaw (diracProba ω)

end MatrixModel

/-- Corollary 3.3 for the law characterized by its pure AN boundary parameter.
This formulation uses the pure boundary law specified by the displayed parameter. -/
theorem corollary_3_3_boundaryLaw (B : Orbital.BoundaryTheorems 1 zero_lt_one) (ω : Parameters) :
    ∀ᵐ A ∂(pureBoundaryMatrixLaw B ω : Measure InfiniteHermitian),
      ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => Matrix.det (1 - (z / (N : ℂ)) • (corner N A).val))
          (E ω) atTop K := by
  obtain ⟨η, hη, hlaw, hconv⟩ := theorem_3_1_convergence B (pureBoundaryMatrixLaw B ω)
    (pureBoundaryMatrixLaw_invariant B ω)
  rw [pureBoundaryMatrixLaw_boundaryLaw] at hlaw
  have ha : ∀ᵐ t ∂((pureBoundaryMatrixLaw B ω).map η : Measure Parameters), t = ω := by
    rw [hlaw]
    exact ae_eq_dirac id
  have he := (ae_map_iff hη.aemeasurable (measurableSet_eq_fun measurable_id measurable_const)).mp ha
  filter_upwards [hconv, he] with A hA heA
  change η A = ω at heA
  rw [heA] at hA
  exact hA

end OV
