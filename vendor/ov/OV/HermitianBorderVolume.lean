module

public import OV.HermitianBorder

/-! # Entry Lebesgue measure splits exactly under a Hermitian border -/

@[expose] public section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace OV.MatrixModel

def strictUpperSuccIndex {N : ℕ} : StrictUpperIndex N ⊕ Fin N → StrictUpperIndex (N + 1)
  | .inl p => ⟨(p.val.1.castSucc,p.val.2.castSucc), p.property⟩
  | .inr i => ⟨(i.castSucc,Fin.last N), i.isLt⟩

theorem strictUpperSuccIndex_bijective (N : ℕ) : Function.Bijective (@strictUpperSuccIndex N) := by
  constructor
  · intro p q he
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        apply congrArg Sum.inl
        apply Subtype.ext
        have hh := congrArg Subtype.val he
        exact Prod.ext (Fin.castSucc_injective N (congrArg Prod.fst hh))
          (Fin.castSucc_injective N (congrArg Prod.snd hh))
      | inr j =>
        have hh := congrArg (fun p : StrictUpperIndex (N + 1) => p.val.2.val) he
        dsimp [strictUpperSuccIndex] at hh
        have := p.val.2.isLt
        omega
    | inr i =>
      cases q with
      | inl q =>
        have hh := congrArg (fun p : StrictUpperIndex (N + 1) => p.val.2.val) he
        dsimp [strictUpperSuccIndex] at hh
        have := q.val.2.isLt
        omega
      | inr j =>
        exact congrArg Sum.inr (Fin.castSucc_injective N (congrArg (fun p => p.val.1) he))
  · rintro ⟨⟨i,j⟩,hij⟩
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i => exact ⟨.inr i, rfl⟩
    | cast j =>
      induction i using Fin.lastCases with
      | last => have := j.isLt; simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij; omega
      | cast i => exact ⟨.inl ⟨(i,j),hij⟩, rfl⟩

noncomputable def strictUpperSuccEquiv (N : ℕ) : StrictUpperIndex N ⊕ Fin N ≃ StrictUpperIndex (N + 1) :=
  Equiv.ofBijective strictUpperSuccIndex (strictUpperSuccIndex_bijective N)

noncomputable def splitUpperEquiv (N : ℕ) : (StrictUpperIndex (N + 1) → ℂ) ≃ᵐ
    (StrictUpperIndex N → ℂ) × (Fin N → ℂ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : StrictUpperIndex (N + 1) => ℂ) (strictUpperSuccEquiv N)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : StrictUpperIndex N ⊕ Fin N => ℂ))

theorem splitUpperEquiv_apply (N : ℕ) (z : StrictUpperIndex (N + 1) → ℂ) :
    splitUpperEquiv N z = ((fun p => z ⟨(p.val.1.castSucc,p.val.2.castSucc), p.property⟩),
      fun i => z ⟨(i.castSucc,Fin.last N),i.isLt⟩) := rfl

theorem splitUpperEquiv_volume (N : ℕ) : MeasurePreserving (splitUpperEquiv N)
    (volume : Measure (StrictUpperIndex (N + 1) → ℂ))
    ((volume : Measure (StrictUpperIndex N → ℂ)).prod (volume : Measure (Fin N → ℂ))) := by
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : StrictUpperIndex N ⊕ Fin N => ℂ)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : StrictUpperIndex (N + 1) => ℂ)
      (strictUpperSuccEquiv N)).symm)

/-- A cyclic rearrangement of four independent measure blocks. -/
theorem measurePreserving_cycleFour {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (τ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.2,p.2.1),(p.2.2,p.1.1)))
      ((μ.prod ν).prod (ρ.prod τ)) ((ν.prod ρ).prod (τ.prod μ)) := by
  have h1 := measurePreserving_prodAssoc μ ν (ρ.prod τ)
  have h2 := Measure.measurePreserving_swap (μ := μ) (ν := ν.prod (ρ.prod τ))
  have h3 := (measurePreserving_prodAssoc ν ρ τ).symm.prod (MeasurePreserving.id μ)
  have h4 := measurePreserving_prodAssoc (ν.prod ρ) τ μ
  exact h4.comp (h3.comp (h2.comp h1))

noncomputable def splitEntryBorder (N : ℕ) (c : HermitianEntryCoordinates (N + 1)) :
    HermitianEntryCoordinates N × ((Fin N → ℂ) × ℝ) :=
  ((fun i => c.1 i.castSucc, (splitUpperEquiv N c.2).1),
    ((splitUpperEquiv N c.2).2, c.1 (Fin.last N)))

theorem splitEntryBorder_volume (N : ℕ) : MeasurePreserving (splitEntryBorder N)
    (hermitianEntryVolume (N + 1))
    ((hermitianEntryVolume N).prod ((volume : Measure (Fin N → ℂ)).prod (volume : Measure ℝ))) := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).prod
    (splitUpperEquiv_volume N)
  have h2 := measurePreserving_cycleFour (volume : Measure ℝ) (volume : Measure (Fin N → ℝ))
    (volume : Measure (StrictUpperIndex N → ℂ)) (volume : Measure (Fin N → ℂ))
  have he : splitEntryBorder N =
      (fun p : (ℝ × (Fin N → ℝ)) × ((StrictUpperIndex N → ℂ) × (Fin N → ℂ)) =>
        ((p.1.2,p.2.1),(p.2.2,p.1.1))) ∘
          Prod.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)) (splitUpperEquiv N) := by
    funext c
    apply Prod.ext
    · apply Prod.ext
      · funext i; simp [splitEntryBorder, Prod.map, MeasurableEquiv.piFinSuccAbove, Fin.init]
      · rfl
    · rfl
  rw [he]
  exact h2.comp h1

/-- Independent-entry Lebesgue measure has no extra border Jacobian. -/
theorem hermitianLebesgue_borderCoordinates (N : ℕ) :
    (hermitianLebesgue (N + 1)).map (borderCoordinates N) =
      (hermitianLebesgue N).prod ((volume : Measure (Fin N → ℂ)).prod (volume : Measure ℝ)) := by
  rw [hermitianLebesgue, Measure.map_map (continuous_borderCoordinates N).measurable
    (continuous_fromEntryCoordinates (N + 1)).measurable]
  have he : borderCoordinates N ∘ fromEntryCoordinates =
      (fun p : HermitianEntryCoordinates N × ((Fin N → ℂ) × ℝ) => (fromEntryCoordinates p.1,p.2)) ∘
        splitEntryBorder N := by
    funext c
    apply Prod.ext
    · apply (entryCoordinatesHomeomorph N).injective
      change entryCoordinates (restrict (Nat.le_succ N) (fromEntryCoordinates c)) =
        entryCoordinates (fromEntryCoordinates (splitEntryBorder N c).1)
      rw [entryCoordinates_fromEntryCoordinates]
      apply Prod.ext
      · funext i
        change ((fromEntryCoordinates c).val i.castSucc i.castSucc).re = c.1 i.castSucc
        simp
      · funext p
        change (fromEntryCoordinates c).val p.val.1.castSucc p.val.2.castSucc =
          c.2 ⟨(p.val.1.castSucc,p.val.2.castSucc),p.property⟩
        exact fromEntryCoordinates_upper c ⟨(p.val.1.castSucc,p.val.2.castSucc),p.property⟩
    · apply Prod.ext
      · funext i
        change (fromEntryCoordinates c).val i.castSucc (Fin.last N) = c.2 ⟨(i.castSucc,Fin.last N),i.isLt⟩
        exact fromEntryCoordinates_upper c ⟨(i.castSucc,Fin.last N),i.isLt⟩
      · change ((fromEntryCoordinates c).val (Fin.last N) (Fin.last N)).re = c.1 (Fin.last N)
        simp
  have hm : Measurable (fun p : HermitianEntryCoordinates N × ((Fin N → ℂ) × ℝ) =>
      (fromEntryCoordinates p.1,p.2)) :=
    ((continuous_fromEntryCoordinates N).measurable.comp measurable_fst).prodMk measurable_snd
  rw [he, ← Measure.map_map hm (splitEntryBorder_volume N).measurable,
    (splitEntryBorder_volume N).map_eq]
  have hp := Measure.map_prod_map (hermitianEntryVolume N)
    ((volume : Measure (Fin N → ℂ)).prod (volume : Measure ℝ))
    (continuous_fromEntryCoordinates N).measurable measurable_id
  rw [Measure.map_id] at hp
  change _ = ((hermitianEntryVolume N).map fromEntryCoordinates).prod _
  have hf : (fun p : HermitianEntryCoordinates N × ((Fin N → ℂ) × ℝ) => (fromEntryCoordinates p.1,p.2)) =
      Prod.map (@fromEntryCoordinates N) (id : ((Fin N → ℂ) × ℝ) → _) := by funext p; rfl
  exact (congrArg (fun f => Measure.map f ((hermitianEntryVolume N).prod
    ((volume : Measure (Fin N → ℂ)).prod (volume : Measure ℝ)))) hf).trans hp.symm

/-- Fubini in the exact entry normalization, for arbitrary nonnegative Borel
functions, rather than only invariant or spectral functions. -/
theorem lintegral_hermitianLebesgue_border (N : ℕ) (f : Hermitian (N + 1) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ A, f A ∂hermitianLebesgue (N + 1) =
      ∫⁻ A, (∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (borderHermitian A v t)) ∂hermitianLebesgue N := by
  have hm : Measurable (fun p : Hermitian N × ((Fin N → ℂ) × ℝ) => f (borderHermitian p.1 p.2.1 p.2.2)) :=
    hf.comp (continuous_borderHermitian N).measurable
  have he : (∫⁻ p, f (borderHermitian p.1 p.2.1 p.2.2)
      ∂(hermitianLebesgue (N + 1)).map (borderCoordinates N)) =
      ∫⁻ A, f A ∂hermitianLebesgue (N + 1) := by
    rw [lintegral_map hm (continuous_borderCoordinates N).measurable]
    apply lintegral_congr
    intro A
    rw [borderHermitian_borderCoordinates]
  calc
    _ = _ := he.symm
    _ = ∫⁻ A, (∫⁻ p : (Fin N → ℂ) × ℝ,
        f (borderHermitian A p.1 p.2) ∂(volume.prod volume)) ∂hermitianLebesgue N := by
      rw [hermitianLebesgue_borderCoordinates]
      exact lintegral_prod _ hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro A
      have hA : Measurable (fun p : (Fin N → ℂ) × ℝ => f (borderHermitian A p.1 p.2)) :=
        hm.comp measurable_prodMk_left
      exact lintegral_prod _ hA.aemeasurable

end OV.MatrixModel
