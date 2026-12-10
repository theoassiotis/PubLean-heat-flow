module

public import OV.MatrixProjective
public import OV.DixonAnderson

/-! # Reduction of unitary branching to the Haar-row Dirichlet law

The Dirichlet law is deliberately a hypothesis here: this module proves the
algebraic/measurable reduction, and does not postulate that missing probability
theorem as a global axiom or an instance.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

theorem continuous_rowWeights (N : ℕ) (i : Fin (N + 1)) :
    Continuous (fun U : UnitaryMatrix (N + 1) => rowWeights U i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact (((continuous_subtype_val : Continuous
    (Subtype.val : UnitaryMatrix (N + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)).matrix_elem i j).norm).pow 2

theorem measurable_rowWeights (N : ℕ) (i : Fin (N + 1)) :
    Measurable (fun U : UnitaryMatrix (N + 1) => rowWeights U i) :=
  (continuous_rowWeights N i).measurable

/-- The Dirichlet law of the squared moduli of a Haar unitary row, as used in theta=1 branching. -/
def HaarRowDirichlet : Prop :=
  ∀ N, (unitaryHaar (N + 1)).map (fun U => rowWeights U (Fin.last N)) =
    Orbital.symmetricDirichlet N 1

theorem compression_spectrum_law_of_haarRowDirichlet (hrow : HaarRowDirichlet)
    (N : ℕ) (x : Tuple (N + 1)) :
    (matrixOrbitalKernel (N + 1) x).map
      (fun A => eigenvalues (restrict (Nat.le_succ N) A)) =
        Orbital.dixonAndersonKernel N 1 (by norm_num) x := by
  have hm : Measurable (fun U : UnitaryMatrix (N + 1) => conjugate U (diagonal x)) :=
    ((continuous_conjugate (N + 1)).comp (continuous_id.prodMk continuous_const)).measurable
  have hc : Measurable (fun A : Hermitian (N + 1) => eigenvalues (restrict (Nat.le_succ N) A)) :=
    (measurable_eigenvalues N).comp (continuous_restrict _).measurable
  have hr : Measurable (Orbital.interlacingRoots x) :=
    ((Orbital.continuous_interlacingRoots N).comp (continuous_const.prodMk continuous_id)).measurable
  rw [matrixOrbitalKernel_apply, Measure.map_map hc hm, Orbital.dixonAndersonKernel_apply,
    ← hrow N, Measure.map_map hr (measurable_rowWeights N (Fin.last N))]
  congr 1
  funext U
  exact eigenvalues_compression x U

/-- Once the row law is identified, every invariant finite matrix law has the
correct one-step spectral branching law, with no restriction on its top spectrum. -/
theorem invariant_compression_spectrum_of_haarRowDirichlet (hrow : HaarRowDirichlet)
    (N : ℕ) (μ : Measure (Hermitian (N + 1))) [IsProbabilityMeasure μ]
    (hμ : UnitarilyInvariant μ) :
    (μ.map (restrict (Nat.le_succ N))).map eigenvalues =
      Orbital.dixonAndersonKernel N 1 (by norm_num) ∘ₘ (μ.map eigenvalues) := by
  have hc : Measurable (fun A : Hermitian (N + 1) => eigenvalues (restrict (Nat.le_succ N) A)) :=
    (measurable_eigenvalues N).comp (continuous_restrict _).measurable
  rw [Measure.map_map (measurable_eigenvalues N) (continuous_restrict _).measurable]
  change μ.map (fun A => eigenvalues (restrict (Nat.le_succ N) A)) = _
  conv_lhs => rw [← invariant_eq_spectral_mixture μ hμ]
  rw [Measure.map_comp _ _ hc]
  congr 1
  ext x : 1
  rw [Kernel.map_apply _ hc]
  exact compression_spectrum_law_of_haarRowDirichlet hrow N x

end OV.MatrixModel
