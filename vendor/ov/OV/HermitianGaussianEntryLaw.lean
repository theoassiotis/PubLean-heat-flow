module

public import OV.HermitianEntryCoordinates

/-! # Finite GUE law in genuine independent-entry coordinates -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

noncomputable def gaussianEntryLaw (N : ℕ) : Measure (HermitianEntryCoordinates N) :=
  (Measure.pi (fun _ : Fin N => gaussianReal 0 1)).prod
    (Measure.pi (fun _ : StrictUpperIndex N => standardComplexGaussian))

instance gaussianEntryLaw_probability (N : ℕ) : IsProbabilityMeasure (gaussianEntryLaw N) := by
  unfold gaussianEntryLaw
  infer_instance

theorem strictUpperNatPair_injective (N : ℕ) :
    Function.Injective (fun p : StrictUpperIndex N => (p.val.1.val, p.val.2.val)) := by
  intro p q he
  apply Subtype.ext
  exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

theorem gueCoordinatesLaw_entryVectors (N : ℕ) :
    gueCoordinatesLaw.map (fun s => ((fun i : Fin N => s.1 i.val),
      (fun p : StrictUpperIndex N => s.2 (p.val.1.val, p.val.2.val)))) = gaussianEntryLaw N := by
  rw [gaussianEntryLaw, ← infinitePi_injective_coordinates (gaussianReal 0 1)
    Fin.val Fin.val_injective,
    ← infinitePi_injective_coordinates standardComplexGaussian _ (strictUpperNatPair_injective N)]
  have hR : Measurable (fun (s : ℕ → ℝ) (i : Fin N) => s i.val) := by fun_prop
  have hC : Measurable (fun (s : ℕ × ℕ → ℂ) (p : StrictUpperIndex N) => s (p.val.1.val, p.val.2.val)) := by fun_prop
  exact (Measure.map_prod_map _ _ hR hC).symm

/-- The real diagonal and complex strict upper coordinates are jointly
independent with the coordinate laws specified by `gaussianEntryLaw`. -/
theorem gaussianHermitianLaw_entryCoordinates (N : ℕ) :
    (gaussianHermitianLaw N).map entryCoordinates = gaussianEntryLaw N := by
  rw [← gueLaw_corner_eq_gaussianHermitianLaw N, gueLaw,
    Measure.map_map (measurable_corner N) measurable_gueFromCoordinates,
    Measure.map_map (continuous_entryCoordinates N).measurable
      ((measurable_corner N).comp measurable_gueFromCoordinates)]
  have he : entryCoordinates ∘ (corner N ∘ gueFromCoordinates) =
      fun s : GUECoordinates => ((fun i : Fin N => s.1 i.val),
        (fun p : StrictUpperIndex N => s.2 (p.val.1.val, p.val.2.val))) := by
    funext s
    apply Prod.ext
    · funext i
      change ((gueFromCoordinates s).val i.val i.val).re = _
      simp [gueFromCoordinates]
    · funext p
      have hlt : p.val.1.val < p.val.2.val := p.property
      change (gueFromCoordinates s).val p.val.1.val p.val.2.val = _
      simp [gueFromCoordinates, hlt, hlt.ne]
  rw [he, gueCoordinatesLaw_entryVectors]

theorem gaussianEntryLaw_map_fromEntryCoordinates (N : ℕ) :
    (gaussianEntryLaw N).map fromEntryCoordinates = gaussianHermitianLaw N := by
  rw [← gaussianHermitianLaw_entryCoordinates N,
    Measure.map_map (continuous_fromEntryCoordinates N).measurable (continuous_entryCoordinates N).measurable]
  have he : fromEntryCoordinates ∘ entryCoordinates = (id : Hermitian N → _) :=
    funext fromEntryCoordinates_entryCoordinates
  rw [he, Measure.map_id]

end OV.MatrixModel
