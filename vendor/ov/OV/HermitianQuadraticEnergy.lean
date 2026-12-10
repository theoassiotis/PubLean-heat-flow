module

public import OV.HermitianEntryCoordinates
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The coordinate quadratic form is trace(A^2)

The off-diagonal factor two is essential for both the GUE density and the
normalization of independent-entry Lebesgue measure.
-/

@[expose] public section

open Matrix Finset

namespace OV.MatrixModel

noncomputable def hermitianEnergy {N : ℕ} (A : Hermitian N) : ℝ := (A.val * A.val).trace.re

theorem hermitianEnergy_eq_sum {N : ℕ} (A : Hermitian N) :
    hermitianEnergy A = ∑ i, ∑ j, Complex.normSq (A.val i j) := by
  unfold hermitianEnergy Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← A.property.apply j i]
  simp [Complex.mul_conj]

theorem sum_symmetric_matrix {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + 2 * ∑ p : StrictUpperIndex N, f p.val.1 p.val.2 := by
  have hs (i j : Fin N) : f i j =
      (if i = j then f i j else 0) + (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    by_cases he : i = j
    · subst j; simp
    · by_cases hij : i < j
      · simp [he, hij, not_lt_of_ge hij.le]
      · have hji : j < i := by omega
        simp [he, hij, hji]
  have hu : (∑ i : Fin N, ∑ j : Fin N, if i < j then f i j else 0) =
      ∑ p : StrictUpperIndex N, f p.val.1 p.val.2 := by
    rw [← Fintype.sum_prod_type (fun p : Fin N × Fin N => if p.1 < p.2 then f p.1 p.2 else 0)]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by intro p; simp) (fun p : Fin N × Fin N => f p.1 p.2)
  have hl : (∑ i : Fin N, ∑ j : Fin N, if j < i then f i j else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hf j i]
  calc
    _ = ∑ i : Fin N, ∑ j : Fin N,
      ((if i = j then f i j else 0) + (if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl (fun j _ => hs i j)
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hl, hu]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring

theorem hermitianEnergy_eq_entryCoordinates {N : ℕ} (A : Hermitian N) :
    hermitianEnergy A = (∑ i, (A.val i i).re^2) +
      2 * ∑ p : StrictUpperIndex N, ‖A.val p.val.1 p.val.2‖^2 := by
  rw [hermitianEnergy_eq_sum, sum_symmetric_matrix]
  · congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [← hermitian_diagonal_real A i, Complex.normSq_ofReal]
      simp [pow_two]
    · simp only [Complex.normSq_eq_norm_sq]
  · intro i j
    have he : starRingEnd ℂ (A.val i j) = A.val j i := A.property.apply j i
    exact (Complex.normSq_conj (A.val i j)).symm.trans (congrArg Complex.normSq he)

theorem hermitianEnergy_conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N) :
    hermitianEnergy (conjugate U A) = hermitianEnergy A := by
  have hU : star (U : Matrix (Fin N) (Fin N) ℂ) * U = 1 := Unitary.coe_star_mul_self U
  have he : (conjugate U A).val * (conjugate U A).val =
      (U : Matrix (Fin N) (Fin N) ℂ) * (A.val * A.val) * star (U : Matrix (Fin N) (Fin N) ℂ) := by
    change (U.val * A.val * star U.val) * (U.val * A.val * star U.val) = _
    calc
      _ = U.val * A.val * (star U.val * U.val) * A.val * star U.val := by simp only [mul_assoc]
      _ = _ := by rw [hU]; simp [mul_assoc]
  unfold hermitianEnergy
  rw [he, Matrix.trace_mul_cycle, hU, one_mul]

end OV.MatrixModel
