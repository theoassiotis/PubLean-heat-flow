module

public import OV.ComplexSquaredRadiusVolume
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Determinant of a diagonal matrix with a border -/

@[expose] public section

open Matrix Finset

namespace OV.MatrixModel

noncomputable def arrowMatrix {R : Type*} [Zero R] {N : ℕ}
    (d b c : Fin N → R) (a : R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of (fun i => Fin.lastCases (Fin.snoc c a)
    (fun i => Fin.snoc (fun j => if i = j then d i else 0) (b i)) i)

theorem arrowMatrix_eq_blocks {R : Type*} [Zero R] {N : ℕ} (d b c : Fin N → R) (a : R) :
    arrowMatrix d b c a = (Matrix.fromBlocks (Matrix.diagonal d)
      (Matrix.of (fun i (_ : Fin 1) => b i)) (Matrix.of (fun (_ : Fin 1) j => c j))
        (Matrix.of (fun (_ _ : Fin 1) => a))).submatrix
          (finSumFinEquiv.symm : Fin (N + 1) → Fin N ⊕ Fin 1) finSumFinEquiv.symm := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [arrowMatrix, finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last, Matrix.diagonal_apply]

theorem det_arrowMatrix_of_ne_zero {K : Type*} [Field K] {N : ℕ}
    (d b c : Fin N → K) (a : K) (hd : ∀ i, d i ≠ 0) :
    (arrowMatrix d b c a).det = a * ∏ i, d i -
      ∑ i, c i * b i * ∏ j ∈ univ.erase i, d j := by
  let D : Matrix (Fin N) (Fin N) K := Matrix.diagonal d
  have hD : IsUnit D.det := by
    change IsUnit ((Matrix.diagonal d).det)
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i))
  let : Invertible D := Matrix.invertibleOfIsUnitDet D hD
  have hInv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j; simp [hd i]
    · simp [hij]
  have he := Matrix.det_fromBlocks₁₁ D (Matrix.of (fun i (_ : Fin 1) => b i))
    (Matrix.of (fun (_ : Fin 1) j => c j)) (Matrix.of (fun (_ _ : Fin 1) => a))
  rw [arrowMatrix_eq_blocks, Matrix.det_submatrix_equiv_self]
  change (Matrix.fromBlocks D _ _ _).det = _
  rw [he, Matrix.invOf_eq_nonsing_inv]
  dsimp only [D]
  rw [hInv, Matrix.det_diagonal, Matrix.det_fin_one]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true ]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_prod_erase univ d (Finset.mem_univ i)]
    field_simp [hd i]

theorem arrowMatrix_map {R S : Type*} [Semiring R] [Semiring S] {N : ℕ}
    (f : R →+* S) (d b c : Fin N → R) (a : R) :
    (arrowMatrix d b c a).map f = arrowMatrix (fun i => f (d i)) (fun i => f (b i))
      (fun i => f (c i)) (f a) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [arrowMatrix, apply_ite f]

theorem det_arrowMatrix_domain {R : Type*} [CommRing R] [IsDomain R] {N : ℕ}
    (d b c : Fin N → R) (a : R) (hd : ∀ i, d i ≠ 0) :
    (arrowMatrix d b c a).det = a * ∏ i, d i -
      ∑ i, c i * b i * ∏ j ∈ univ.erase i, d j := by
  let F := FractionRing R
  let f : R →+* F := algebraMap R F
  have hf : Function.Injective f := IsFractionRing.injective R F
  apply hf
  calc
    f (arrowMatrix d b c a).det = ((arrowMatrix d b c a).map f).det := f.map_det _
    _ = (arrowMatrix (fun i => f (d i)) (fun i => f (b i)) (fun i => f (c i)) (f a)).det := by
      rw [arrowMatrix_map]
    _ = f a * ∏ i, f (d i) - ∑ i, f (c i) * f (b i) * ∏ j ∈ univ.erase i, f (d j) :=
      det_arrowMatrix_of_ne_zero _ _ _ _ (fun i => fun h => hd i (hf (by simpa using h)))
    _ = _ := by simp only [map_sub, map_mul, map_sum, map_prod]

end OV.MatrixModel
