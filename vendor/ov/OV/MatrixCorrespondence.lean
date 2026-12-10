module

public import OV.MatrixFiniteArrays

/-! # The invariant matrix/coherent theta=1 array bijection -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

theorem coherentMatrixLaws_of_adjacent (μ : (N : ℕ) → ProbabilityMeasure (Hermitian N))
    (hc : ∀ N, (μ (N + 1) : Measure (Hermitian (N + 1))).map (restrict (Nat.le_succ N)) = μ N) :
    CoherentMatrixLaws μ := by
  intro K N hKN
  induction N with
  | zero =>
    have hK : K = 0 := by omega
    subst K
    change (μ 0 : Measure (Hermitian 0)).map id = _
    rw [Measure.map_id]
  | succ N ih =>
    by_cases hK : K = N + 1
    · subst K
      change (μ (N + 1) : Measure (Hermitian (N + 1))).map id = _
      rw [Measure.map_id]
    · have hKN' : K ≤ N := by omega
      have hf : restrict hKN' ∘ restrict (Nat.le_succ N) = restrict hKN := rfl
      rw [← hf, ← Measure.map_map (continuous_restrict hKN').measurable (continuous_restrict _).measurable,
        hc N]
      exact ih hKN'

theorem spectralMixtures_coherent {ν : (N : ℕ) → ProbabilityMeasure (Tuple N)}
    (hc : Orbital.CoherentRows 1 zero_lt_one ν) :
    CoherentMatrixLaws (fun N => spectralMixture (ν N)) := by
  apply coherentMatrixLaws_of_adjacent
  intro N
  change (matrixOrbitalKernel (N + 1) ∘ₘ (ν (N + 1) : Measure (Tuple (N + 1)))).map
    (restrict (Nat.le_succ N)) = matrixOrbitalKernel N ∘ₘ (ν N : Measure (Tuple N))
  rw [spectralMixture_compression, hc N]

noncomputable def matrixFromArray (Q : ProbabilityMeasure InterlacingArray)
    (hc : Orbital.CoherentArrayLaw 1 zero_lt_one Q) : ProbabilityMeasure InfiniteHermitian :=
  infiniteMatrixLaw (spectralMixtures_coherent hc.coherentRows)

theorem matrixFromArray_invariant (Q : ProbabilityMeasure InterlacingArray)
    (hc : Orbital.CoherentArrayLaw 1 zero_lt_one Q) :
    InfiniteInvariant (matrixFromArray Q hc : Measure InfiniteHermitian) :=
  infiniteMatrixLaw_invariant _ (fun _ => spectral_mixture_invariant _)

theorem matrixFromArray_spectralRows (Q : ProbabilityMeasure InterlacingArray)
    (hc : Orbital.CoherentArrayLaw 1 zero_lt_one Q) (N : ℕ) :
    spectralRows (matrixFromArray Q hc) N = Orbital.rowLaw Q N := by
  apply ProbabilityMeasure.toMeasure_injective
  change (matrixFromArray Q hc : Measure InfiniteHermitian).map
    (eigenvalues ∘ corner N) = _
  rw [← Measure.map_map (measurable_eigenvalues N) (measurable_corner N)]
  change ((infiniteMatrixLaw (spectralMixtures_coherent hc.coherentRows) : Measure InfiniteHermitian).map
    (corner N)).map eigenvalues = _
  rw [infiniteMatrixLaw_corner]
  exact spectral_mixture_spectrum (Orbital.rowLaw Q N : Measure (Tuple N))

theorem rowLaw_cornerArray (M : ProbabilityMeasure InfiniteHermitian) (N : ℕ) :
    Orbital.rowLaw (M.map cornerArray) N = spectralRows M N := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((M : Measure InfiniteHermitian).map cornerArray).map (fun a => a.row N) =
    (M : Measure InfiniteHermitian).map (fun A => eigenvalues (corner N A))
  rw [Measure.map_map (InterlacingArray.measurable_row N) measurable_cornerArray]
  rfl

theorem matrixFromArray_cornerArray (Q : ProbabilityMeasure InterlacingArray)
    (hc : Orbital.CoherentArrayLaw 1 zero_lt_one Q) : (matrixFromArray Q hc).map cornerArray = Q := by
  have hi := invariant_cornerArray_coherent (matrixFromArray Q hc) (matrixFromArray_invariant Q hc)
  exact (hi.eq_infiniteArrayLaw hc.coherentRows (fun N =>
    (rowLaw_cornerArray _ N).trans (matrixFromArray_spectralRows Q hc N))).trans
      (hc.eq_infiniteArrayLaw hc.coherentRows (fun _ => rfl)).symm

/-- The beta=2 replacement for the older invariant-matrix classification
interface: the forward map is the actual eigenvalue-corner array law. -/
noncomputable def matrixArrayEquiv :
    {M : ProbabilityMeasure InfiniteHermitian // InfiniteInvariant (M : Measure InfiniteHermitian)} ≃
      {Q : ProbabilityMeasure InterlacingArray // Orbital.CoherentArrayLaw 1 zero_lt_one Q} where
  toFun M := ⟨M.val.map cornerArray, invariant_cornerArray_coherent M.val M.property⟩
  invFun Q := ⟨matrixFromArray Q.val Q.property, matrixFromArray_invariant Q.val Q.property⟩
  left_inv M := by
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    apply invariant_eq_of_cornerArray_law_eq _ _ (matrixFromArray_invariant _ _) M.property
    exact congrArg (fun ρ : ProbabilityMeasure InterlacingArray => (ρ : Measure InterlacingArray))
      (matrixFromArray_cornerArray (M.val.map cornerArray) (invariant_cornerArray_coherent M.val M.property))
  right_inv Q := Subtype.ext (matrixFromArray_cornerArray Q.val Q.property)

end OV.MatrixModel
