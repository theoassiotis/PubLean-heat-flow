module

public import OV.HaarDirichlet
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Embedding U(N) into U(N+1) by a fixed final coordinate -/

@[expose] public section

open Matrix MeasureTheory

namespace OV.MatrixModel

def blockUnitary {N : ℕ} (U : UnitaryMatrix N) :
    unitary (Matrix (Fin N ⊕ Fin 1) (Fin N ⊕ Fin 1) ℂ) :=
  ⟨Matrix.fromBlocks (U : Matrix (Fin N) (Fin N) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (Matrix.fromBlocks (U : Matrix (Fin N) (Fin N) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
      Matrix.fromBlocks (U : Matrix (Fin N) (Fin N) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hU : star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_one,
      Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.one_mul, Matrix.fromBlocks_one] using
      congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => Matrix.fromBlocks M 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) hU⟩

def extendUnitary {N : ℕ} (U : UnitaryMatrix N) : UnitaryMatrix (N + 1) :=
  let e := Matrix.reindexStarAlgEquiv ℂ ℂ (finSumFinEquiv : Fin N ⊕ Fin 1 ≃ Fin (N + 1))
  ⟨e (blockUnitary U).val, Unitary.map_mem e (blockUnitary U).property⟩

@[simp] theorem extendUnitary_castSucc {N : ℕ} (U : UnitaryMatrix N) (i j : Fin N) :
    (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i.castSucc j.castSucc =
      (U : Matrix (Fin N) (Fin N) ℂ) i j := by
  simp [extendUnitary, blockUnitary, Matrix.reindex_apply,
    finSumFinEquiv_symm_apply_castSucc]

@[simp] theorem extendUnitary_castSucc_last {N : ℕ} (U : UnitaryMatrix N) (i : Fin N) :
    (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i.castSucc (Fin.last N) = 0 := by
  simp [extendUnitary, blockUnitary, Matrix.reindex_apply,
    finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last]

@[simp] theorem extendUnitary_last_castSucc {N : ℕ} (U : UnitaryMatrix N) (i : Fin N) :
    (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Fin.last N) i.castSucc = 0 := by
  simp [extendUnitary, blockUnitary, Matrix.reindex_apply,
    finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last]

@[simp] theorem extendUnitary_last_last {N : ℕ} (U : UnitaryMatrix N) :
    (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (Fin.last N) (Fin.last N) = 1 := by
  simp [extendUnitary, blockUnitary, Matrix.reindex_apply, finSumFinEquiv_symm_last]

theorem restrict_conjugate_extend {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian (N + 1)) :
    restrict (Nat.le_succ N) (conjugate (extendUnitary U) A) =
      conjugate U (restrict (Nat.le_succ N) A) := by
  apply Subtype.ext
  ext i j
  change ((extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * A.val *
      star (extendUnitary U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) i.castSucc j.castSucc =
    ((U : Matrix (Fin N) (Fin N) ℂ) * (restrict (Nat.le_succ N) A).val *
      star (U : Matrix (Fin N) (Fin N) ℂ)) i j
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_castSucc,
    extendUnitary_castSucc, extendUnitary_castSucc_last, zero_mul, mul_zero,
    star_zero, add_zero]
  rfl

end OV.MatrixModel
