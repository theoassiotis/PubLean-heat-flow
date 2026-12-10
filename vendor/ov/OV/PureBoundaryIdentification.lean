module

public import OV.GammaDiagonalJointLaw
public import OV.OrbitalTrace

/-! # Identifying equation (8) from the Assiotis–Najnudel diagonal-law theorem

`PureDiagonalTheorem` states the theta=1 diagonal-law part of AN Theorem 1.13.
It is separate from the Theorems 1.16/3.6 interface. There
is no global axiom or presumed inhabitant. The matrix/array trace bridge,
the concrete model's diagonal law, and uniqueness from diagonal laws are proved.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Finset

namespace OV

/-- AN Definition 1.11, indexed from zero. The empty zeroth row makes the
first increment equal to the unique entry in the first row. -/
def arrayDiagonal (a : InterlacingArray) (n : ℕ) : ℝ :=
  (a.row (n + 1)).sum - (a.row n).sum

theorem measurable_arrayDiagonal : Measurable arrayDiagonal :=
  Measurable.of_eval (fun n =>
    ((Tuple.measurable_sum (n + 1)).comp (InterlacingArray.measurable_row (n + 1))).sub
      ((Tuple.measurable_sum n).comp (InterlacingArray.measurable_row n)))

namespace MatrixModel

theorem eigenvalues_sum_eq_trace_re {N : ℕ} (A : Hermitian N) :
    (eigenvalues A).sum = A.val.trace.re := by
  have hs : (∑ i : Fin N, A.property.eigenvalues i) = (eigenvalues A).sum := by
    let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
    calc
      _ = ∑ i : Fin (Fintype.card (Fin N)), A.property.eigenvalues₀ i := Equiv.sum_comp e _
      _ = _ := (Equiv.sum_comp (finCongr (Fintype.card_fin N).symm)
        (fun i => A.property.eigenvalues₀ i)).symm
  rw [A.property.trace_eq_sum_eigenvalues]
  simpa using hs.symm

/-- Principal-corner spectral trace increments are the actual matrix diagonal.
This includes N=0 and all repeated eigenvalues. -/
theorem arrayDiagonal_cornerArray (A : InfiniteHermitian) :
    arrayDiagonal (cornerArray A) = infiniteRealDiagonal A := by
  funext n
  change (eigenvalues (corner (n + 1) A)).sum - (eigenvalues (corner n A)).sum = (A.val n n).re
  rw [eigenvalues_sum_eq_trace_re, eigenvalues_sum_eq_trace_re]
  change (∑ i : Fin (n + 1), A.val i.val i.val).re -
    (∑ i : Fin n, A.val i.val i.val).re = (A.val n n).re
  rw [Fin.sum_univ_castSucc]
  simp

theorem pureBoundaryMatrixLaw_diagonal (B : Orbital.BoundaryTheorems 1 zero_lt_one) (ω : Parameters) :
    (pureBoundaryMatrixLaw B ω : Measure InfiniteHermitian).map infiniteRealDiagonal =
      (B.mixtureLaw (diracProba ω) : Measure InterlacingArray).map arrayDiagonal := by
  have he : infiniteRealDiagonal = arrayDiagonal ∘ cornerArray :=
    funext (fun A => (arrayDiagonal_cornerArray A).symm)
  rw [he, ← Measure.map_map measurable_arrayDiagonal measurable_cornerArray]
  have hm : (pureBoundaryMatrixLaw B ω : Measure InfiniteHermitian).map cornerArray =
      (B.mixtureLaw (diracProba ω) : Measure InterlacingArray) :=
    congrArg (fun q : ProbabilityMeasure InterlacingArray => (q : Measure InterlacingArray))
      (matrixFromArray_cornerArray _ _)
  rw [hm]

end MatrixModel

namespace Orbital
open MatrixModel

/-- The theta=1 part of Assiotis–Najnudel, Theorem 1.13: pure-boundary diagonal
increments are iid with the Gaussian/centered-Gamma law. Shape and rate are
one, with Gaussian variance gamma2, as fixed by AN Definition 1.12's
characteristic function and equation (8) of the entire-function paper.

This is explicit source input, not an extra field silently added to
`BoundaryTheorems`, and not a theorem claimed proved in this project. -/
structure PureDiagonalTheorem (B : BoundaryTheorems 1 zero_lt_one) where
  diagonal_law : ∀ ω : Parameters,
    (B.mixtureLaw (diracProba ω) : Measure InterlacingArray).map arrayDiagonal =
      Measure.infinitePi (fun _ : ℕ => diagonalInputLaw.map (diagonalSeries ω))

end Orbital

namespace MatrixModel

/-- The explicit Gaussian/rank-one law (8) is exactly the pure AN boundary
law, using the diagonal-law hypothesis from Assiotis–Najnudel, Theorem 1.13. -/
theorem equation8Law_eq_pureBoundaryMatrixLaw
    (B : Orbital.BoundaryTheorems 1 zero_lt_one) (D : Orbital.PureDiagonalTheorem B) (ω : Parameters) :
    equation8Law ω = pureBoundaryMatrixLaw B ω := by
  apply ProbabilityMeasure.toMeasure_injective
  apply infiniteInvariant_eq_of_diagonal_law_eq _ _ (equation8Law_invariant ω)
    (pureBoundaryMatrixLaw_invariant B ω)
  rw [equation8Law_joint_diagonal, pureBoundaryMatrixLaw_diagonal, D.diagonal_law]

/-- The boundary parameter law of the concrete model is the prescribed
Dirac measure; no older OV matrix-classification theorem is an input. -/
theorem equation8Law_boundaryLaw
    (B : Orbital.BoundaryTheorems 1 zero_lt_one) (D : Orbital.PureDiagonalTheorem B) (ω : Parameters) :
    matrixBoundaryLaw B (equation8Law ω) (equation8Law_invariant ω) = diracProba ω := by
  have he : (⟨equation8Law ω, equation8Law_invariant ω⟩ :
      {M : ProbabilityMeasure InfiniteHermitian // InfiniteInvariant (M : Measure InfiniteHermitian)}) =
      ⟨pureBoundaryMatrixLaw B ω, pureBoundaryMatrixLaw_invariant B ω⟩ :=
    Subtype.ext (equation8Law_eq_pureBoundaryMatrixLaw B D ω)
  have hh := congrArg (fun M :
      {M : ProbabilityMeasure InfiniteHermitian // InfiniteInvariant (M : Measure InfiniteHermitian)} =>
        matrixBoundaryLaw B M.val M.property) he
  exact hh.trans (pureBoundaryMatrixLaw_boundaryLaw B ω)

end MatrixModel

open MatrixModel Filter Set
open scoped Topology

/-- **Corollary 3.3 for the explicit equation (8) probability measure**, with
the Assiotis–Najnudel results as explicit hypotheses. All compact sets share one
probability-one event, and the determinant uses the exact source z/N scaling. -/
theorem corollary_3_3_equation8
    (B : Orbital.BoundaryTheorems 1 zero_lt_one) (D : Orbital.PureDiagonalTheorem B) (ω : Parameters) :
    ∀ᵐ A ∂(equation8Law ω : Measure InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => Matrix.det (1 - (z / (N : ℂ)) • (corner N A).val))
        (E ω) atTop K := by
  rw [equation8Law_eq_pureBoundaryMatrixLaw B D ω]
  exact corollary_3_3_boundaryLaw B ω

end OV
