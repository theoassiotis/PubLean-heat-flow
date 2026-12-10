module

public import OV.MatrixCompressionLaws

/-! # The complete finite orbital factorisation for Hermitian corners -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set

namespace OV.MatrixModel

noncomputable def spectralCorners : (N : ℕ) → Hermitian N → Orbital.Rows N
  | 0 => eigenvalues
  | N + 1 => fun A => (eigenvalues A, spectralCorners N (restrict (Nat.le_succ N) A))

theorem measurable_spectralCorners (N : ℕ) : Measurable (spectralCorners N) := by
  induction N with
  | zero => exact measurable_eigenvalues 0
  | succ N ih => exact (measurable_eigenvalues _).prodMk (ih.comp (continuous_restrict _).measurable)

theorem matrixOrbitalKernel_ae_spectrum (N : ℕ) (x : Tuple N) :
    ∀ᵐ A ∂matrixOrbitalKernel N x, eigenvalues A = x := by
  have he : ∀ᵐ y ∂(matrixOrbitalKernel N x).map eigenvalues, y = x := by
    rw [matrixOrbitalKernel_spectrum]
    exact ae_eq_dirac id
  exact (ae_map_iff (measurable_eigenvalues N).aemeasurable
    (measurableSet_eq_fun measurable_id measurable_const)).mp he

theorem matrixOrbitalKernel_spectralCorners (N : ℕ) (x : Tuple N) :
    (matrixOrbitalKernel N x).map (spectralCorners N) = Orbital.orbitalKernel 1 zero_lt_one N x := by
  induction N with
  | zero =>
    rw [spectralCorners, matrixOrbitalKernel_spectrum]
    rfl
  | succ N ih =>
    have hmap : (matrixOrbitalKernel (N + 1) x).map (spectralCorners (N + 1)) =
        ((matrixOrbitalKernel (N + 1) x).map (restrict (Nat.le_succ N))).map
          ((Prod.mk x) ∘ spectralCorners N) := by
      have hm : Measurable ((Prod.mk x) ∘ spectralCorners N) :=
        measurable_prodMk_left.comp (measurable_spectralCorners N)
      rw [Measure.map_map hm (continuous_restrict _).measurable]
      apply Measure.map_congr
      filter_upwards [matrixOrbitalKernel_ae_spectrum (N + 1) x] with A hA
      change (eigenvalues A, spectralCorners N (restrict (Nat.le_succ N) A)) =
        (x, spectralCorners N (restrict (Nat.le_succ N) A))
      rw [hA]
    have hK : (matrixOrbitalKernel N).map (spectralCorners N) = Orbital.orbitalKernel 1 zero_lt_one N := by
      ext y : 1
      rw [Kernel.map_apply _ (measurable_spectralCorners N)]
      exact ih y
    rw [hmap, matrixOrbitalKernel_compression,
      ← Measure.map_map measurable_prodMk_left (measurable_spectralCorners N),
      Measure.map_comp _ _ (measurable_spectralCorners N), hK,
      Orbital.orbitalKernel_succ_apply, Kernel.comp_apply]

theorem invariant_spectralCorners (N : ℕ) (μ : ProbabilityMeasure (Hermitian N))
    (hi : UnitarilyInvariant (μ : Measure (Hermitian N))) :
    (μ : Measure (Hermitian N)).map (spectralCorners N) =
      Orbital.finiteLaw 1 zero_lt_one N (μ.map eigenvalues) := by
  conv_lhs => rw [← invariant_eq_spectral_mixture (μ : Measure (Hermitian N)) hi]
  rw [Measure.map_comp _ _ (measurable_spectralCorners N)]
  have hK : (matrixOrbitalKernel N).map (spectralCorners N) = Orbital.orbitalKernel 1 zero_lt_one N := by
    ext x : 1
    rw [Kernel.map_apply _ (measurable_spectralCorners N)]
    exact matrixOrbitalKernel_spectralCorners N x
  rw [hK]
  rfl

theorem spectralCorners_corner (N : ℕ) (A : InfiniteHermitian) :
    spectralCorners N (corner N A) = Orbital.Rows.ofArray N (cornerArray A) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change (eigenvalues (corner (N + 1) A), spectralCorners N (restrict (Nat.le_succ N) (corner (N + 1) A))) = _
    rw [restrict_corner, ih]
    rfl

/-- The actual eigenvalue-corner array of an invariant infinite Hermitian matrix
has the entire coherent theta=1 factorisation, not just coherent row marginals. -/
theorem invariant_cornerArray_coherent (M : ProbabilityMeasure InfiniteHermitian)
    (hM : InfiniteInvariant (M : Measure InfiniteHermitian)) :
    Orbital.CoherentArrayLaw 1 zero_lt_one (M.map cornerArray) := by
  intro N
  have he := invariant_spectralCorners N (M.map (corner N)) (hM N)
  change ((M : Measure InfiniteHermitian).map (corner N)).map (spectralCorners N) = _ at he
  rw [Measure.map_map (measurable_spectralCorners N) (measurable_corner N)] at he
  change ((M : Measure InfiniteHermitian).map cornerArray).map (Orbital.Rows.ofArray N) = _
  rw [Measure.map_map (Orbital.Rows.measurable_ofArray N) measurable_cornerArray]
  have hf : spectralCorners N ∘ corner N = Orbital.Rows.ofArray N ∘ cornerArray :=
    funext (spectralCorners_corner N)
  rw [hf] at he
  have hrow : (M.map (corner N)).map eigenvalues = Orbital.rowLaw (M.map cornerArray) N := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((M : Measure InfiniteHermitian).map (corner N)).map eigenvalues =
      ((M : Measure InfiniteHermitian).map cornerArray).map (fun a => a.row N)
    rw [Measure.map_map (measurable_eigenvalues N) (measurable_corner N),
      Measure.map_map (InterlacingArray.measurable_row N) measurable_cornerArray]
    rfl
  rw [hrow] at he
  exact he

end OV.MatrixModel
