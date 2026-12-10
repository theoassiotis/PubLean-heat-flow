module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

@[expose] public section
noncomputable section

open Finset

namespace HeatFlow

variable {R : Type*} [CommRing R]

/-- A bordered matrix with scalar top-left corner, top row b, left column a and lower block B. -/
def borderedMatrix {m : ℕ} (B : Matrix (Fin m) (Fin m) R) (a b : Fin m → R) (d : R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j => Fin.cases (Fin.cases d b j) (fun i => Fin.cases (a i) (B i) j) i

omit [CommRing R] in
@[simp] theorem borderedMatrix_zero_zero {m : ℕ} (B : Matrix (Fin m) (Fin m) R)
    (a b : Fin m → R) (d : R) : borderedMatrix B a b d 0 0 = d := rfl
omit [CommRing R] in
@[simp] theorem borderedMatrix_zero_succ {m : ℕ} (B : Matrix (Fin m) (Fin m) R)
    (a b : Fin m → R) (d : R) (j : Fin m) : borderedMatrix B a b d 0 j.succ = b j := rfl
omit [CommRing R] in
@[simp] theorem borderedMatrix_succ_zero {m : ℕ} (B : Matrix (Fin m) (Fin m) R)
    (a b : Fin m → R) (d : R) (i : Fin m) : borderedMatrix B a b d i.succ 0 = a i := rfl
omit [CommRing R] in
@[simp] theorem borderedMatrix_succ_succ {m : ℕ} (B : Matrix (Fin m) (Fin m) R)
    (a b : Fin m → R) (d : R) (i j : Fin m) : borderedMatrix B a b d i.succ j.succ = B i j := rfl

/-- A determinant whose first column is supported only at its first entry. -/
theorem det_updateCol_single_zero {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (t : R) :
    (A.updateCol 0 (Pi.single 0 t)).det = t * (A.submatrix Fin.succ Fin.succ).det := by
  have hm : (A.updateCol 0 (Pi.single 0 t)).submatrix Fin.succ Fin.succ =
      A.submatrix Fin.succ Fin.succ := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [hm]


private theorem first_column_decomposition {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (fun i => A i 0) = Pi.single 0 (A 0 0) + ∑ i : Fin m, Pi.single i.succ (A i.succ 0) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Pi.single_apply, Fin.succ_inj]

/-- Decompose a determinant by its first-column coordinate vectors. -/
theorem det_eq_sum_updateCol_single {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    A.det = (A.updateCol 0 (Pi.single 0 (A 0 0))).det +
      ∑ i : Fin m, (A.updateCol 0 (Pi.single i.succ (A i.succ 0))).det := by
  calc
    A.det = Matrix.cramer A (fun i => A i 0) 0 := by simp [Matrix.cramer_apply]
    _ = _ := by
      rw [first_column_decomposition, map_add, map_sum]
      simp only [Pi.add_apply, Finset.sum_apply, Matrix.cramer_apply]

/-- Moving the single nonzero first-column entry to the first row gives the
row-replacement correction with exactly one minus sign. -/
theorem det_bordered_updateCol_single_succ {m : ℕ}
    (B : Matrix (Fin m) (Fin m) R) (a b : Fin m → R) (d : R) (i : Fin m) :
    ((borderedMatrix B a b d).updateCol 0 (Pi.single i.succ (a i))).det =
      -(a i * (B.updateRow i b).det) := by
  let S := (borderedMatrix B a b d).updateCol 0 (Pi.single i.succ (a i))
  let T := S.submatrix (Equiv.swap 0 i.succ) id
  have hminor : T.submatrix Fin.succ Fin.succ = B.updateRow i b := by
    ext r s
    by_cases hr : r = i
    · subst r
      simp [T, S, Matrix.submatrix_apply, Matrix.updateRow_apply]
    · simp [T, S, Matrix.submatrix_apply, Equiv.swap_apply_def, Matrix.updateRow_apply, hr, Fin.succ_inj]
  have hcol : (fun r => T r 0) = Pi.single 0 (a i) := by
    ext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [T, S, Matrix.submatrix_apply]
    · by_cases hr : r = i
      · subst r
        simp [T, S, Matrix.submatrix_apply]
      · simp [T, S, Matrix.submatrix_apply, Equiv.swap_apply_def, hr, Fin.succ_inj]
  have hT : T.det = a i * (B.updateRow i b).det := by
    calc
      T.det = (T.updateCol 0 (Pi.single 0 (a i))).det := by rw [← hcol, Matrix.updateCol_eq_self]
      _ = _ := by rw [det_updateCol_single_zero, hminor]
  have hswap : T.det = -S.det := by
    change (S.submatrix (Equiv.swap 0 i.succ) id).det = -S.det
    rw [Matrix.det_permute, Equiv.Perm.sign_swap (Ne.symm (Fin.succ_ne_zero i))]
    simp
  rw [hswap] at hT
  exact neg_eq_iff_eq_neg.mp hT

/-- Exact bordered determinant formula over any commutative ring; no inverse
or nonsingularity premise is needed. -/
theorem det_borderedMatrix {m : ℕ} (B : Matrix (Fin m) (Fin m) R)
    (a b : Fin m → R) (d : R) :
    (borderedMatrix B a b d).det = d * B.det -
      ∑ i : Fin m, a i * (B.updateRow i b).det := by
  rw [det_eq_sum_updateCol_single, det_updateCol_single_zero]
  have hm : (borderedMatrix B a b d).submatrix Fin.succ Fin.succ = B := by
    ext i j
    rfl
  simp only [borderedMatrix_zero_zero, hm, borderedMatrix_succ_zero,
    det_bordered_updateCol_single_succ, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The replacement-row determinant is linear in the new row, with the exact adjugate coefficients. -/
theorem det_updateRow_eq_sum_adjugate {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n R) (i : n) (b : n → R) :
    (B.updateRow i b).det = ∑ j, b j * B.adjugate j i := by
  have hb : b = ∑ j : n, b j • Pi.single j (1 : R) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hb]
  change Matrix.detRowAlternating (Function.update (fun k => B k) i
      (∑ j : n, b j • Pi.single j (1 : R))) = _
  rw [Matrix.detRowAlternating.map_update_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change (B.updateRow i (b j • Pi.single j 1)).det = _
  rw [Matrix.det_updateRow_smul, ← Matrix.adjugate_apply]

end HeatFlow
