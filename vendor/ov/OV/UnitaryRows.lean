module

public import OV.HaarBranchingReduction
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Extending unit vectors to unitary matrices -/

@[expose] public section

open Matrix MeasureTheory Set Module WithLp

namespace OV.MatrixModel

theorem exists_unitary_column {N : ℕ} (v : EuclideanSpace ℂ (Fin (N + 1)))
    (hv : ‖v‖ = 1) (i : Fin (N + 1)) :
    ∃ U : UnitaryMatrix (N + 1), ∀ j, (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) j i = v j := by
  classical
  have ho : Orthonormal ℂ (({i} : Set (Fin (N + 1))).domRestrict
      (fun _ : Fin (N + 1) => v)) := by
    apply orthonormal_subsingleton_iff.mpr
    intro _
    exact hv
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨⟨(EuclideanSpace.basisFun (Fin (N + 1)) ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun (Fin (N + 1)) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  intro j
  change (EuclideanSpace.basisFun (Fin (N + 1)) ℂ).toBasis.toMatrix b j i = v j
  rw [Basis.toMatrix_apply, hb i (mem_singleton i)]
  rfl

/-- Any complex unit vector can occur as a specified row of a unitary matrix. -/
theorem exists_unitary_row {N : ℕ} (v : EuclideanSpace ℂ (Fin (N + 1)))
    (hv : ‖v‖ = 1) (i : Fin (N + 1)) :
    ∃ U : UnitaryMatrix (N + 1), ∀ j, (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i j = v j := by
  let w : EuclideanSpace ℂ (Fin (N + 1)) := toLp 2 (fun j => star (v j))
  have hw : ‖w‖ = 1 := by
    have he : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, w, norm_star]
    rw [hv] at he
    nlinarith [norm_nonneg w]
  obtain ⟨U, hU⟩ := exists_unitary_column w hw i
  refine ⟨star U, ?_⟩
  intro j
  simp only [Unitary.coe_star, Matrix.star_apply, hU j]
  exact star_star (v j)

end OV.MatrixModel
