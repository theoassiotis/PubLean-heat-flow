module

public import HeatFlow.SchurDifferential
public import HeatFlow.EllipticMatrixDensity

@[expose] public section
noncomputable section

open MeasureTheory

namespace HeatFlow

private def lowerIndexOfEntry (n : ℕ) :
    {ij : Fin n × Fin n // ij.2 < ij.1} ≃ SchurLowerIndex n where
  toFun ij := SchurLowerIndex.mk ij.val.1 ij.val.2 ij.property
  invFun ij := ⟨(ij.row, ij.col), ij.col_lt_row⟩
  left_inv _ := rfl
  right_inv _ij := SchurLowerIndex.ext rfl rfl

private def upperIndexOfEntry (n : ℕ) :
    {ij : Fin n × Fin n // ¬ij.2 < ij.1} ≃ SchurUpperIndex n where
  toFun ij := ⟨ij.val, le_of_not_gt ij.property⟩
  invFun ij := ⟨ij.val, not_lt_of_ge ij.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Splitting the entries into lower and upper coordinates preserves the exact
matrix Lebesgue reference measure, with ordinary product volume on the split space. -/
theorem measurePreserving_schurMatrixCoordinates (N : Size) :
    MeasurePreserving (schurMatrixCoordinates (n := (N : ℕ)))
      (ellipticMatrixLebesgue N) (volume : Measure (SchurCoordinates (N : ℕ))) := by
  let n := (N : ℕ)
  let lo := lowerIndexOfEntry n
  let up := upperIndexOfEntry n
  let p : Fin n × Fin n → Prop := fun ij => ij.2 < ij.1
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n × Fin n => ℂ) p
  let l := MeasurableEquiv.piCongrLeft (fun _ : SchurLowerIndex n => ℂ) lo
  let u := MeasurableEquiv.piCongrLeft (fun _ : SchurUpperIndex n => ℂ) up
  have hm := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n × Fin n => ℂ) p
  have hl := volume_measurePreserving_piCongrLeft (fun _ : SchurLowerIndex n => ℂ) lo
  have hu := volume_measurePreserving_piCongrLeft (fun _ : SchurUpperIndex n => ℂ) up
  have hh := (hl.prod hu).comp hm
  have hflat : MeasurePreserving (ellipticMatrixCoordinates N) (ellipticMatrixLebesgue N) volume := by
    refine ⟨(ellipticMatrixCoordinates N).measurable, ?_⟩
    rw [ellipticMatrixLebesgue, Measure.map_map (ellipticMatrixCoordinates N).measurable
      (ellipticMatrixCoordinates N).symm.measurable]
    have he : (ellipticMatrixCoordinates N : Mat N → EllipticCoordinateSpace N) ∘
        (ellipticMatrixCoordinates N).symm = id :=
      funext (ellipticMatrixCoordinates N).apply_symm_apply
    rw [he, Measure.map_id]
  have he : (schurMatrixCoordinates (n := n) : Mat N → SchurCoordinates n) =
      (fun q => (l q.1, u q.2)) ∘ e ∘ ellipticMatrixCoordinates N := by
    funext A
    apply Prod.ext
    · funext i
      obtain ⟨j, rfl⟩ := lo.surjective i
      change A (lo j).row (lo j).col = l (e (ellipticMatrixCoordinates N A)).1 (lo j)
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    · funext i
      obtain ⟨j, rfl⟩ := up.surjective i
      change A (up j).row (up j).col = u (e (ellipticMatrixCoordinates N A)).2 (up j)
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
  rw [he]
  exact hh.comp hflat

end HeatFlow
