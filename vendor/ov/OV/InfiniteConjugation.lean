module

public import OV.UnitaryDirectedSystem
public import OV.MatrixArrays

/-! # Conjugating an infinite Hermitian matrix by a finite unitary block

All finite corners are obtained by ordinary finite matrix conjugation after
appending identity coordinates. This constructs conjugation by diag(U,I)
without using an undefined infinite matrix multiplication.
-/

@[expose] public section

open Matrix MeasureTheory Set

namespace OV.MatrixModel

def conjugatedCorner {N : ℕ} (U : UnitaryMatrix N) (A : InfiniteHermitian) (K : ℕ) : Hermitian K :=
  restrict (le_max_right N K)
    (conjugate (extendUnitaryTo (le_max_left N K) U) (corner (max N K) A))

theorem continuous_conjugatedCorner {N : ℕ} (U : UnitaryMatrix N) (K : ℕ) :
    Continuous (fun A => conjugatedCorner U A K) :=
  (continuous_restrict _).comp (((continuous_conjugate _).comp
    (continuous_const.prodMk continuous_id)).comp (continuous_corner _))

theorem conjugatedCorner_of_ge {N K : ℕ} (U : UnitaryMatrix N) (A : InfiniteHermitian) (h : N ≤ K) :
    conjugatedCorner U A K = conjugate (extendUnitaryTo h U) (corner K A) := by
  have ht : ∀ L (hNL : N ≤ L) (hKL : K ≤ L), L = K →
      restrict hKL (conjugate (extendUnitaryTo hNL U) (corner L A)) =
        conjugate (extendUnitaryTo h U) (corner K A) := by
    intro L hNL hKL he
    subst L
    rfl
  exact ht (max N K) (le_max_left N K) (le_max_right N K) (max_eq_right h)

theorem conjugatedCorner_eq_restrict {N K L : ℕ} (U : UnitaryMatrix N) (A : InfiniteHermitian)
    (hNL : N ≤ L) (hKL : K ≤ L) :
    conjugatedCorner U A K = restrict hKL (conjugate (extendUnitaryTo hNL U) (corner L A)) := by
  have hML : max N K ≤ L := max_le hNL hKL
  rw [← restrict_comp (le_max_right N K) hML,
    restrict_conjugate_extended (le_max_left N K) hML, restrict_corner]
  rfl

theorem conjugatedCorners_compatible {N : ℕ} (U : UnitaryMatrix N) (A : InfiniteHermitian) :
    CompatibleCorners (fun K => conjugatedCorner U A K) := by
  intro K M hKM
  change restrict hKM (conjugatedCorner U A M) = conjugatedCorner U A K
  rw [conjugatedCorner_eq_restrict U A (le_max_left N M) (le_max_right N M),
    conjugatedCorner_eq_restrict U A (le_max_left N M) (hKM.trans (le_max_right N M)),
    restrict_comp]

theorem corner_assemble_of_compatible (r : CornerRows) (hr : CompatibleCorners r) (K : ℕ) :
    corner K (assembleCorners r) = r K := by
  have hm : r ∈ range cornerRows := by rw [range_cornerRows]; exact hr
  obtain ⟨A, rfl⟩ := hm
  rfl

/-- The literal action H -> diag(U,I) H diag(U*,I), defined by its finite
corners. Its definition retains the cross-block entries. -/
def infiniteConjugate {N : ℕ} (U : UnitaryMatrix N) (A : InfiniteHermitian) : InfiniteHermitian :=
  assembleCorners (fun K => conjugatedCorner U A K)

theorem continuous_infiniteConjugate {N : ℕ} (U : UnitaryMatrix N) : Continuous (infiniteConjugate U) :=
  continuous_assembleCorners.comp (continuous_pi (continuous_conjugatedCorner U))

theorem measurable_infiniteConjugate {N : ℕ} (U : UnitaryMatrix N) : Measurable (infiniteConjugate U) :=
  (continuous_infiniteConjugate U).measurable

theorem corner_infiniteConjugate {N : ℕ} (U : UnitaryMatrix N) (A : InfiniteHermitian) (K : ℕ) :
    corner K (infiniteConjugate U A) = conjugatedCorner U A K :=
  corner_assemble_of_compatible _ (conjugatedCorners_compatible U A) K

theorem corner_infiniteConjugate_of_ge {N K : ℕ} (U : UnitaryMatrix N) (A : InfiniteHermitian)
    (h : N ≤ K) :
    corner K (infiniteConjugate U A) = conjugate (extendUnitaryTo h U) (corner K A) := by
  rw [corner_infiniteConjugate, conjugatedCorner_of_ge U A h]

theorem infiniteHermitian_ext_of_large_corners (N : ℕ) {A B : InfiniteHermitian}
    (h : ∀ K, N ≤ K → corner K A = corner K B) : A = B := by
  apply Subtype.ext
  ext i j
  let K := N + max i j + 1
  have hi : i < K := by dsimp [K]; omega
  have hj : j < K := by dsimp [K]; omega
  exact congrArg (fun C : Hermitian K => C.val ⟨i, hi⟩ ⟨j, hj⟩) (h K (by dsimp [K]; omega))

theorem infiniteConjugate_extend {N M : ℕ} (h : N ≤ M) (U : UnitaryMatrix N) (A : InfiniteHermitian) :
    infiniteConjugate (extendUnitaryTo h U) A = infiniteConjugate U A := by
  apply infiniteHermitian_ext_of_large_corners M
  intro K hMK
  rw [corner_infiniteConjugate_of_ge _ _ hMK,
    corner_infiniteConjugate_of_ge _ _ (h.trans hMK), extendUnitaryTo_trans h hMK]

theorem infiniteConjugate_one (N : ℕ) (A : InfiniteHermitian) :
    infiniteConjugate (1 : UnitaryMatrix N) A = A := by
  apply infiniteHermitian_ext_of_large_corners N
  intro K hNK
  rw [corner_infiniteConjugate_of_ge _ _ hNK, extendUnitaryTo_one, conjugate_one]

theorem infiniteConjugate_mul {N : ℕ} (U V : UnitaryMatrix N) (A : InfiniteHermitian) :
    infiniteConjugate (U * V) A = infiniteConjugate U (infiniteConjugate V A) := by
  apply infiniteHermitian_ext_of_large_corners N
  intro K hNK
  rw [corner_infiniteConjugate_of_ge _ _ hNK, corner_infiniteConjugate_of_ge _ _ hNK,
    corner_infiniteConjugate_of_ge _ _ hNK, extendUnitaryTo_mul, conjugate_mul]

def infiniteConjugateEquiv {N : ℕ} (U : UnitaryMatrix N) : Equiv.Perm InfiniteHermitian where
  toFun := infiniteConjugate U
  invFun := infiniteConjugate U⁻¹
  left_inv A := by rw [← infiniteConjugate_mul, inv_mul_cancel, infiniteConjugate_one]
  right_inv A := by rw [← infiniteConjugate_mul, mul_inv_cancel, infiniteConjugate_one]

def infiniteConjugateHom (N : ℕ) : UnitaryMatrix N →* Equiv.Perm InfiniteHermitian where
  toFun := infiniteConjugateEquiv
  map_one' := Equiv.ext (infiniteConjugate_one N)
  map_mul' U V := Equiv.ext (infiniteConjugate_mul U V)

theorem infiniteConjugateHom_extend {N M : ℕ} (h : N ≤ M) (U : UnitaryMatrix N) :
    infiniteConjugateHom M (extendUnitaryTo h U) = infiniteConjugateHom N U :=
  Equiv.ext (infiniteConjugate_extend h U)

/-- The direct-limit group acts by the compatible finite-block conjugations. -/
def unitaryInfinityAction : UnitaryInfinity →* Equiv.Perm InfiniteHermitian where
  toFun := DirectLimit.lift unitarySystem (fun N => infiniteConjugateHom N)
    (fun _N _M h U => (infiniteConjugateHom_extend h U).symm)
  map_one' := DirectLimit.lift_one (f := unitarySystem) (fun N => infiniteConjugateHom N) _
  map_mul' := fun U V => DirectLimit.lift_mul (f := unitarySystem) (fun N => infiniteConjugateHom N) _ U V

instance : MulAction UnitaryInfinity InfiniteHermitian where
  smul U A := unitaryInfinityAction U A
  one_smul A := by change unitaryInfinityAction 1 A = A; rw [map_one]; rfl
  mul_smul U V A := by change unitaryInfinityAction (U * V) A = _; rw [map_mul]; rfl

@[simp] theorem unitaryInfinityOf_smul (N : ℕ) (U : UnitaryMatrix N) (A : InfiniteHermitian) :
    unitaryInfinityOf N U • A = infiniteConjugate U A := rfl

theorem measurable_unitaryInfinity_smul (U : UnitaryInfinity) :
    Measurable (fun A : InfiniteHermitian => U • A) := by
  obtain ⟨N, V, rfl⟩ := DirectLimit.exists_eq_mk unitarySystem U
  exact measurable_infiniteConjugate V

end OV.MatrixModel
