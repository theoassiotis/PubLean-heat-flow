module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section

open Finset MvPolynomial

namespace HeatFlow.MatrixHeatAlgebra

variable {R σ n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- Leibniz rule for a finite product, in a form adapted to row replacement. -/
theorem pderiv_prod_update (x : σ) (s : Finset n)
    (f : n → MvPolynomial σ R) :
    pderiv x (∏ i ∈ s, f i) =
      ∑ i ∈ s, ∏ j ∈ s, Function.update f i (pderiv x (f i)) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.sum_insert ha]
    simp only [Function.update_self, Finset.prod_insert ha]
    have hs : (∏ j ∈ s, Function.update f a (pderiv x (f a)) j) = ∏ j ∈ s, f j := by
      apply Finset.prod_congr rfl
      intro j hj
      exact Function.update_of_ne (ne_of_mem_of_not_mem hj ha) _ _
    rw [hs]
    simp only [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha).symm]

/-- A partial derivative of a determinant differentiates exactly one row at a time. -/
theorem pderiv_det (x : σ) (A : Matrix n n (MvPolynomial σ R)) :
    pderiv x A.det = ∑ i, (A.updateRow i (fun j => pderiv x (A i j))).det := by
  classical
  have hd (B : Matrix n n (MvPolynomial σ R)) :
      B.det = ∑ p : Equiv.Perm n, (Equiv.Perm.sign p : ℤ) * ∏ i, B i (p i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp_rw [hd, map_sum, pderiv_mul, pderiv_prod_update]
  simp only [Derivation.map_intCast, zero_mul, zero_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  by_cases h : j = i
  · subst j
    simp [Matrix.updateRow_apply]
  · simp [Matrix.updateRow_apply, h]

/-- If only one row depends on a variable, only that row contributes. -/
theorem pderiv_det_of_row_support (x : σ) (A : Matrix n n (MvPolynomial σ R))
    (i : n) (h : ∀ k, k ≠ i → ∀ j, pderiv x (A k j) = 0) :
    pderiv x A.det = (A.updateRow i (fun j => pderiv x (A i j))).det := by
  classical
  rw [pderiv_det]
  apply Finset.sum_eq_single i
  · intro k hk hki
    apply Matrix.det_eq_zero_of_row_eq_zero k
    intro j
    simp [h k hki j]
  · simp

/-- The universal matrix pencil has one variable for the spectral parameter and
one variable for each matrix entry. -/
def pencil (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n (MvPolynomial (Option (n × n)) R) :=
  Matrix.scalar n (X none : MvPolynomial (Option (n × n)) R) -
    Matrix.of (fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) R))

/-- The universal characteristic polynomial, with matrix entries still formal. -/
def characteristic (n : Type*) [Fintype n] [DecidableEq n] :
    MvPolynomial (Option (n × n)) R := (pencil (R := R) n).det

/-- The constant row arising from differentiation in a matrix entry. -/
def entryRow (j : n) : n → MvPolynomial (Option (n × n)) R :=
  fun l => if l = j then -1 else 0

omit [Fintype n] in
@[simp]
theorem pderiv_entryRow (x : Option (n × n)) (j l : n) :
    pderiv x (entryRow (R := R) j l) = 0 := by
  classical
  by_cases h : l = j <;> simp [entryRow, h, Derivation.map_one_eq_zero]

@[simp]
theorem pderiv_pencil_entry (i j k l : n) :
    pderiv (some (i, j)) (pencil (R := R) n k l) =
      if k = i then entryRow (R := R) j l else 0 := by
  classical
  simp only [pencil, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.of_apply, map_sub, entryRow]
  split_ifs <;> simp_all


/-- Differentiation with respect to an entry replaces its row by a negative unit row. -/
theorem pderiv_characteristic_entry (i j : n) :
    pderiv (some (i, j)) (characteristic (R := R) n) =
      ((pencil (R := R) n).updateRow i (entryRow j)).det := by
  rw [characteristic, pderiv_det_of_row_support _ _ i]
  · simp
  · intro k hki l
    simp [hki]

/-- Swapping two replacement rows reverses the determinant sign. -/
theorem det_updateRow_swap (A : Matrix n n (MvPolynomial σ R)) (i j : n)
    (hij : i ≠ j) (u v : n → MvPolynomial σ R) :
    ((A.updateRow i u).updateRow j v).det =
      -((A.updateRow i v).updateRow j u).det := by
  have hm : (A.updateRow i u).updateRow j v =
      ((A.updateRow i v).updateRow j u).submatrix (Equiv.swap i j) id := by
    ext k l
    by_cases hki : k = i
    · subst k
      simp [Matrix.updateRow_apply, hij]
    · by_cases hkj : k = j
      · subst k
        simp [Matrix.updateRow_apply, hij]
      · simp [Matrix.updateRow_apply, Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  rw [hm, Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp

/-- A second entry derivative replaces a second row, unless the row was already constant. -/
theorem pderiv_det_entry_updated (i j k l : n) :
    pderiv (some (k, l)) (((pencil (R := R) n).updateRow i (entryRow j)).det) =
      if k = i then 0 else
        (((pencil (R := R) n).updateRow i (entryRow j)).updateRow k (entryRow l)).det := by
  have hs : ∀ m, m ≠ k → ∀ q,
      pderiv (some (k, l)) ((pencil (R := R) n).updateRow i (entryRow j) m q) = 0 := by
    intro m hmk q
    by_cases hmi : m = i
    · simp [Matrix.updateRow_apply, hmi]
    · simp [Matrix.updateRow_apply, hmi, hmk]
  rw [pderiv_det_of_row_support _ _ k hs]
  by_cases hki : k = i
  · simp only [hki, Matrix.updateRow_self, pderiv_entryRow, ↓reduceIte]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro q
    simp
  · simp [Matrix.updateRow_apply, hki]

/-- The exchange of two columns in the two differentiated rows changes the sign. -/
theorem pderiv_characteristic_mixed (i j : n) :
    pderiv (some (i, j)) (pderiv (some (j, i)) (characteristic (R := R) n)) =
      -pderiv (some (i, i)) (pderiv (some (j, j)) (characteristic (R := R) n)) := by
  simp only [pderiv_characteristic_entry, pderiv_det_entry_updated]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    exact det_updateRow_swap _ j i (Ne.symm hij) _ _

@[simp]
theorem pderiv_pencil_spectral (i j : n) :
    pderiv none (pencil (R := R) n i j) = -entryRow (R := R) i j := by
  classical
  simp only [pencil, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.of_apply, map_sub, entryRow]
  split_ifs <;> simp_all

/-- Spectral differentiation is the negative sum of diagonal-entry differentiation. -/
theorem pderiv_characteristic_spectral :
    pderiv none (characteristic (R := R) n) =
      -∑ i : n, pderiv (some (i, i)) (characteristic (R := R) n) := by
  conv_lhs => rw [characteristic, pderiv_det]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pderiv_characteristic_entry]
  simp only [pderiv_pencil_spectral]
  have hr : (fun j => -entryRow (R := R) i j) = (-1 : MvPolynomial (Option (n × n)) R) • entryRow i := by
    ext j
    simp
  rw [hr, Matrix.det_updateRow_smul]
  simp

/-- The universal determinant satisfies the matrix-entry heat identity. -/
theorem characteristic_hessian :
    (∑ i : n, ∑ j : n,
      pderiv (some (i, j)) (pderiv (some (j, i)) (characteristic (R := R) n))) =
      -pderiv none (pderiv none (characteristic (R := R) n)) := by
  simp_rw [pderiv_characteristic_mixed]
  rw [pderiv_characteristic_spectral, map_neg, map_sum, neg_neg]
  simp_rw [MvPolynomial.pderiv_comm none, pderiv_characteristic_spectral, map_neg, map_sum]
  simp only [Finset.sum_neg_distrib]

/-- In size two the matrix Hessian equals `-2`, fixing the sign convention. -/
theorem characteristic_hessian_fin_two :
    (∑ i : Fin 2, ∑ j : Fin 2,
      pderiv (some (i, j)) (pderiv (some (j, i))
        (characteristic (R := R) (Fin 2)))) = -2 := by
  rw [characteristic_hessian]
  simp [characteristic, Matrix.det_fin_two, pencil, Matrix.scalar_apply]
  ring

end HeatFlow.MatrixHeatAlgebra
