module

public import OV.UnitaryExtension
public import Mathlib.Algebra.Colimit.DirectLimit

/-! # The standard directed system U(N) -> U(N+1)

The transition maps append identity coordinates. Their direct limit is the
usual finitary unitary group U(infinity).
-/

@[expose] public section

open Matrix MeasureTheory

namespace OV.MatrixModel

theorem extendUnitary_one (N : ℕ) : extendUnitary (1 : UnitaryMatrix N) = 1 := by
  apply Subtype.ext
  simp [extendUnitary, blockUnitary, Matrix.fromBlocks_one]

theorem extendUnitary_mul {N : ℕ} (U V : UnitaryMatrix N) :
    extendUnitary (U * V) = extendUnitary U * extendUnitary V := by
  apply Subtype.ext
  let e := Matrix.reindexStarAlgEquiv ℂ ℂ (finSumFinEquiv : Fin N ⊕ Fin 1 ≃ Fin (N + 1))
  change e (blockUnitary (U * V)).val = e (blockUnitary U).val * e (blockUnitary V).val
  rw [← map_mul]
  congr 1
  simp [blockUnitary, Matrix.fromBlocks_multiply]

def extendUnitaryHom (N : ℕ) : UnitaryMatrix N →* UnitaryMatrix (N + 1) where
  toFun := extendUnitary
  map_one' := extendUnitary_one N
  map_mul' := extendUnitary_mul

theorem extendUnitary_injective (N : ℕ) : Function.Injective (@extendUnitary N) := by
  intro U V h
  apply Subtype.ext
  ext i j
  have he := congrArg (fun W : UnitaryMatrix (N + 1) =>
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i.castSucc j.castSucc) h
  simpa using he

def extendUnitaryTo {N M : ℕ} (h : N ≤ M) (U : UnitaryMatrix N) : UnitaryMatrix M :=
  Nat.leRecOn h (fun {_} => extendUnitary) U

@[simp] theorem extendUnitaryTo_self {N : ℕ} (U : UnitaryMatrix N) :
    extendUnitaryTo (le_refl N) U = U := by
  unfold extendUnitaryTo
  exact Nat.leRecOn_self (motive := fun K => ↥(UnitaryMatrix K)) (next := fun {_} => extendUnitary) U

theorem extendUnitaryTo_succ {N M : ℕ} (h : N ≤ M) (U : UnitaryMatrix N) :
    extendUnitaryTo (h.trans (Nat.le_succ M)) U = extendUnitary (extendUnitaryTo h U) := by
  unfold extendUnitaryTo
  exact Nat.leRecOn_succ (motive := fun K => ↥(UnitaryMatrix K)) (next := fun {_} => extendUnitary) h U

theorem extendUnitaryTo_trans {N M K : ℕ} (hNM : N ≤ M) (hMK : M ≤ K) (U : UnitaryMatrix N) :
    extendUnitaryTo (hNM.trans hMK) U = extendUnitaryTo hMK (extendUnitaryTo hNM U) := by
  unfold extendUnitaryTo
  exact Nat.leRecOn_trans (motive := fun K => ↥(UnitaryMatrix K)) (next := fun {_} => extendUnitary) hNM hMK U

theorem extendUnitaryTo_one {N M : ℕ} (h : N ≤ M) :
    extendUnitaryTo h (1 : UnitaryMatrix N) = 1 := by
  induction M, h using Nat.le_induction with
  | base => exact extendUnitaryTo_self _
  | succ M h ih => rw [extendUnitaryTo_succ h, ih, extendUnitary_one]

theorem extendUnitaryTo_mul {N M : ℕ} (h : N ≤ M) (U V : UnitaryMatrix N) :
    extendUnitaryTo h (U * V) = extendUnitaryTo h U * extendUnitaryTo h V := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M h ih => rw [extendUnitaryTo_succ h, extendUnitaryTo_succ h,
      extendUnitaryTo_succ h, ih, extendUnitary_mul]

def extendUnitaryToHom {N M : ℕ} (h : N ≤ M) : UnitaryMatrix N →* UnitaryMatrix M where
  toFun := extendUnitaryTo h
  map_one' := extendUnitaryTo_one h
  map_mul' := extendUnitaryTo_mul h

theorem extendUnitaryTo_injective {N M : ℕ} (h : N ≤ M) : Function.Injective (extendUnitaryTo h) :=
  Nat.leRecOn_injective (C := fun K => ↥(UnitaryMatrix K)) h
    (fun {K} => @extendUnitary K) (fun K => extendUnitary_injective K)

def unitarySystem (N M : ℕ) (h : N ≤ M) : UnitaryMatrix N →* UnitaryMatrix M := extendUnitaryToHom h

instance unitarySystem_directed : DirectedSystem (fun N => UnitaryMatrix N) (unitarySystem · · ·) where
  map_self := fun {_} U => extendUnitaryTo_self U
  map_map := fun {_ _ _} hNM hMK U => (extendUnitaryTo_trans hNM hMK U).symm

/-- U(infinity) = direct limit of the finite unitary groups under U -> diag(U,1). -/
abbrev UnitaryInfinity := DirectLimit (fun N => UnitaryMatrix N) unitarySystem

def unitaryInfinityOf (N : ℕ) (U : UnitaryMatrix N) : UnitaryInfinity := ⟦⟨N, U⟩⟧

theorem unitaryInfinityOf_injective (N : ℕ) : Function.Injective (unitaryInfinityOf N) :=
  DirectLimit.mk_injective unitarySystem (fun _ _ h => extendUnitaryTo_injective h) N

@[simp] theorem unitaryInfinityOf_extend {N M : ℕ} (h : N ≤ M) (U : UnitaryMatrix N) :
    unitaryInfinityOf M (extendUnitaryTo h U) = unitaryInfinityOf N U := DirectLimit.mk_apply _ _ _ h

theorem restrict_conjugate_extendUnitaryTo {N M : ℕ} (h : N ≤ M) (U : UnitaryMatrix N)
    (A : Hermitian M) :
    restrict h (conjugate (extendUnitaryTo h U) A) = conjugate U (restrict h A) := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M h ih =>
    rw [extendUnitaryTo_succ h, ← restrict_comp h (Nat.le_succ M),
      restrict_conjugate_extend, ih, restrict_comp]

theorem restrict_conjugate_extended {N K M : ℕ} (hNK : N ≤ K) (hKM : K ≤ M)
    (U : UnitaryMatrix N) (A : Hermitian M) :
    restrict hKM (conjugate (extendUnitaryTo (hNK.trans hKM) U) A) =
      conjugate (extendUnitaryTo hNK U) (restrict hKM A) := by
  rw [extendUnitaryTo_trans hNK hKM, restrict_conjugate_extendUnitaryTo hKM]

end OV.MatrixModel
