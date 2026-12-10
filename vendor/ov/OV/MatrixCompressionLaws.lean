module

public import OV.UnitaryExtension
public import OV.InfiniteOrbital

/-! # Invariant compression and theta=1 coherent spectral marginals -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

theorem invariant_restrict {N : ℕ} (μ : Measure (Hermitian (N + 1)))
    (hμ : UnitarilyInvariant μ) : UnitarilyInvariant (μ.map (restrict (Nat.le_succ N))) := by
  intro U
  have hU : Measurable (conjugate U) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  have heU : Measurable (conjugate (extendUnitary U)) :=
    ((continuous_conjugate (N + 1)).comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.map_map hU (continuous_restrict _).measurable]
  have he : conjugate U ∘ restrict (Nat.le_succ N) =
      restrict (Nat.le_succ N) ∘ conjugate (extendUnitary U) := by
    funext A
    exact (restrict_conjugate_extend U A).symm
  rw [he, ← Measure.map_map (continuous_restrict _).measurable heU, hμ]

theorem matrixOrbitalKernel_compression (N : ℕ) (x : Tuple (N + 1)) :
    (matrixOrbitalKernel (N + 1) x).map (restrict (Nat.le_succ N)) =
      matrixOrbitalKernel N ∘ₘ (Orbital.dixonAndersonKernel N 1 (by norm_num) x) := by
  have hi := invariant_restrict (matrixOrbitalKernel (N + 1) x)
    (matrixOrbitalKernel_invariant (N + 1) x)
  have he := (invariant_eq_spectral_mixture
    ((matrixOrbitalKernel (N + 1) x).map (restrict (Nat.le_succ N))) hi).symm
  rw [Measure.map_map (measurable_eigenvalues N) (continuous_restrict _).measurable] at he
  change (matrixOrbitalKernel (N + 1) x).map (restrict (Nat.le_succ N)) =
    matrixOrbitalKernel N ∘ₘ ((matrixOrbitalKernel (N + 1) x).map
      (fun A => eigenvalues (restrict (Nat.le_succ N) A))) at he
  rw [matrixOrbitalKernel_compression_spectrum] at he
  exact he

theorem matrixOrbitalKernel_compression_kernel (N : ℕ) :
    (matrixOrbitalKernel (N + 1)).map (restrict (Nat.le_succ N)) =
      matrixOrbitalKernel N ∘ₖ Orbital.dixonAndersonKernel N 1 (by norm_num) := by
  ext x : 1
  rw [Kernel.map_apply _ (continuous_restrict _).measurable, Kernel.comp_apply]
  exact matrixOrbitalKernel_compression N x

theorem spectralMixture_compression (N : ℕ) (ν : Measure (Tuple (N + 1))) :
    (matrixOrbitalKernel (N + 1) ∘ₘ ν).map (restrict (Nat.le_succ N)) =
      matrixOrbitalKernel N ∘ₘ (Orbital.dixonAndersonKernel N 1 (by norm_num) ∘ₘ ν) := by
  rw [Measure.map_comp _ _ (continuous_restrict _).measurable,
    matrixOrbitalKernel_compression_kernel, Measure.comp_assoc]

noncomputable def spectralRows (M : ProbabilityMeasure InfiniteHermitian) (N : ℕ) :
    ProbabilityMeasure (Tuple N) := M.map (fun A => eigenvalues (corner N A))

theorem invariant_coherentSpectralRows (M : ProbabilityMeasure InfiniteHermitian)
    (hM : InfiniteInvariant (M : Measure InfiniteHermitian)) :
    Orbital.CoherentRows 1 zero_lt_one (spectralRows M) := by
  intro N
  have he := invariant_compression_spectrum_of_haarRowDirichlet haarRowDirichlet N
    ((M : Measure InfiniteHermitian).map (corner (N + 1))) (hM (N + 1))
  rw [Measure.map_map (continuous_restrict _).measurable (measurable_corner _)] at he
  have hf : restrict (Nat.le_succ N) ∘ corner (N + 1) = corner N := rfl
  rw [hf, Measure.map_map (measurable_eigenvalues N) (measurable_corner N),
    Measure.map_map (measurable_eigenvalues (N + 1)) (measurable_corner (N + 1))] at he
  exact he.symm

end OV.MatrixModel
