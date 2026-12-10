module

public import OV.MatrixCorrespondence
public import OV.ArrayRealisation

/-! # Theorem 3.1 from the Assiotis–Najnudel boundary input at theta=1

The matrix/array correspondence and Haar branching are proved in this project.
The only external probability input is the AN boundary interface B.
-/

@[expose] public section

open Matrix MeasureTheory Filter Set
open scoped Topology

namespace OV.MatrixModel

noncomputable def matrixBoundaryLaw (B : Orbital.BoundaryTheorems 1 zero_lt_one)
    (M : ProbabilityMeasure InfiniteHermitian) (hM : InfiniteInvariant (M : Measure InfiniteHermitian)) :
    ProbabilityMeasure Parameters :=
  B.boundaryLaw (M.map cornerArray) (invariant_cornerArray_coherent M hM)

theorem det_scaled_corner_eq_product (A : InfiniteHermitian) (N : ℕ) (z : ℂ) :
    Matrix.det (1 - (z / (N : ℂ)) • (corner N A).val) =
      ∏ i : Fin N, (1 - z * (((cornerArray A).row N).x i : ℂ) / (N : ℂ)) := by
  rw [det_one_sub_smul]
  apply Finset.prod_congr rfl
  intro i _
  change 1 - z / (N : ℂ) * (((cornerArray A).row N).x i : ℂ) = _
  ring

def MatrixRealisesLP (M : ProbabilityMeasure InfiniteHermitian) (ρ : ProbabilityMeasure LaguerrePolya) : Prop :=
  ∃ F : InfiniteHermitian → LaguerrePolya, Measurable F ∧ M.map F = ρ ∧
    ∀ᵐ A ∂(M : Measure InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => Matrix.det (1 - (z / (N : ℂ)) • (corner N A).val))
        ((F A).val : ℂ → ℂ) atTop K

end MatrixModel

open MatrixModel

/-- First assertion of Theorem 3.1, with the boundary law supplied by AN through
the proved actual corner-array correspondence. -/
theorem theorem_3_1_convergence (B : Orbital.BoundaryTheorems 1 zero_lt_one)
    (M : ProbabilityMeasure InfiniteHermitian) (hM : InfiniteInvariant (M : Measure InfiniteHermitian)) :
    ∃ ω : InfiniteHermitian → Parameters, Measurable ω ∧ M.map ω = matrixBoundaryLaw B M hM ∧
      ∀ᵐ A ∂(M : Measure InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => Matrix.det (1 - (z / (N : ℂ)) • (corner N A).val))
          (E (ω A)) atTop K := by
  obtain ⟨ω, hω, hlaw, hov⟩ := B.exists_boundary (M.map cornerArray) (invariant_cornerArray_coherent M hM)
  refine ⟨ω ∘ cornerArray, hω.comp measurable_cornerArray, ?_, ?_⟩
  · have he : M.map (ω ∘ cornerArray) = (M.map cornerArray).map ω := by
      apply ProbabilityMeasure.toMeasure_injective
      exact (Measure.map_map hω measurable_cornerArray).symm
    exact he.trans hlaw
  · have ha := (Measure.tendsto_ae_map measurable_cornerArray.aemeasurable).eventually hov
    filter_upwards [ha] with A hA
    have ht := (proposition_2_5 (cornerArray A).normalizedRows (ω (cornerArray A))).mp hA
    intro K hK
    have htu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp ht K (subset_univ K) hK
    convert htu using 1
    funext N z
    exact det_scaled_corner A N z
    rfl

theorem theorem_3_1_limitLaw (B : Orbital.BoundaryTheorems 1 zero_lt_one)
    (M : ProbabilityMeasure InfiniteHermitian) (hM : InfiniteInvariant (M : Measure InfiniteHermitian)) :
    MatrixRealisesLP M (parameterLawPushforward (matrixBoundaryLaw B M hM)) := by
  obtain ⟨ω, hω, hlaw, hconv⟩ := theorem_3_1_convergence B M hM
  refine ⟨fun A => parameterHomeomorphLP (ω A), parameterHomeomorphLP.measurable.comp hω, ?_, hconv⟩
  rw [map_parameterFunctionLaw M hω, hlaw]

/-- Every random LP law is realised by a unitarily invariant infinite Hermitian
matrix, at the source scaling z/N. -/
theorem theorem_3_1_realisation (B : Orbital.BoundaryTheorems 1 zero_lt_one)
    (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃ M : ProbabilityMeasure InfiniteHermitian,
      InfiniteInvariant (M : Measure InfiniteHermitian) ∧ MatrixRealisesLP M ρ := by
  have B2 : Orbital.BoundaryTheorems ((2 : ℝ) / 2) (div_pos (by norm_num) (by norm_num)) := by
    simpa using B
  obtain ⟨Q, hc, F, hF, hlaw, hconv⟩ := theorem_4_3_realisation 2 (by norm_num) B2 ρ
  have hc1 : Orbital.CoherentArrayLaw 1 zero_lt_one Q := by simpa using hc
  let M := matrixFromArray Q hc1
  have hMQ : M.map cornerArray = Q := matrixFromArray_cornerArray Q hc1
  refine ⟨M, matrixFromArray_invariant Q hc1, F ∘ cornerArray, hF.comp measurable_cornerArray, ?_, ?_⟩
  · have he : M.map (F ∘ cornerArray) = (M.map cornerArray).map F := by
      apply ProbabilityMeasure.toMeasure_injective
      exact (Measure.map_map hF measurable_cornerArray).symm
    rw [he, hMQ, hlaw]
  · have ha : ∀ᵐ a ∂(M.map cornerArray : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
          ((F a).val : ℂ → ℂ) atTop K := by rw [hMQ]; exact hconv
    filter_upwards [(Measure.tendsto_ae_map measurable_cornerArray.aemeasurable).eventually ha] with A hA
    intro K hK
    convert hA K hK using 1
    funext N z
    exact det_scaled_corner_eq_product A N z
    rfl

/-- **Theorem 3.1**, convergence for invariant matrix laws and realization of probability laws on Laguerre–Pólya functions. -/
theorem theorem_3_1 (B : Orbital.BoundaryTheorems 1 zero_lt_one) :
    (∀ (M : ProbabilityMeasure InfiniteHermitian) (hM : InfiniteInvariant (M : Measure InfiniteHermitian)),
      ∃ ω : InfiniteHermitian → Parameters, Measurable ω ∧ M.map ω = matrixBoundaryLaw B M hM ∧
        ∀ᵐ A ∂(M : Measure InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => Matrix.det (1 - (z / (N : ℂ)) • (corner N A).val))
            (E (ω A)) atTop K) ∧
    (∀ ρ : ProbabilityMeasure LaguerrePolya, ∃ M : ProbabilityMeasure InfiniteHermitian,
      InfiniteInvariant (M : Measure InfiniteHermitian) ∧ MatrixRealisesLP M ρ) :=
  ⟨theorem_3_1_convergence B, theorem_3_1_realisation B⟩

end OV
