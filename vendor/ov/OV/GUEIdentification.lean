module

public import OV.UpperGaussianIndependence

/-! # Identifying Gaussian Hermitian and coordinate GUE laws -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

def upperCoordinates {N : ℕ} (A : Hermitian N) (p : UpperIndex N) : ℂ := A.val p.val.1 p.val.2

theorem measurable_upperCoordinates (N : ℕ) : Measurable (@upperCoordinates N) :=
  Measurable.of_eval (fun p => (measurable_matrixEntry p.val.1 p.val.2).comp measurable_subtype_coe)

theorem upperCoordinates_injective (N : ℕ) : Function.Injective (@upperCoordinates N) := by
  intro A B h
  apply Subtype.ext
  ext i j
  by_cases hij : i ≤ j
  · exact congrFun h ⟨(i, j), hij⟩
  · have hji : j ≤ i := le_of_not_ge hij
    have he := congrFun h ⟨(j, i), hji⟩
    change A.val j i = B.val j i at he
    rw [← A.property.apply i j, ← B.property.apply i j, he]

theorem eq_of_upper_independent {N : ℕ} (μ ν : Measure (Hermitian N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : iIndepFun (fun p A => upperCoordinates A p) μ)
    (hν : iIndepFun (fun p A => upperCoordinates A p) ν)
    (he : ∀ p, μ.map (fun A => upperCoordinates A p) = ν.map (fun A => upperCoordinates A p)) : μ = ν := by
  apply ((measurable_upperCoordinates N).measurableEmbedding (upperCoordinates_injective N)).map_injective
  have hm (p : UpperIndex N) : Measurable (fun A : Hermitian N => upperCoordinates A p) :=
    (measurable_pi_apply p).comp (measurable_upperCoordinates N)
  change μ.map (fun A p => upperCoordinates A p) = ν.map (fun A p => upperCoordinates A p)
  rw [hμ.map_fun_eq_pi_map (fun p => (hm p).aemeasurable),
    hν.map_fun_eq_pi_map (fun p => (hm p).aemeasurable)]
  simp_rw [he]

noncomputable def diagonalSamplingIndex {N : ℕ} (p : UpperIndex N) : ℕ :=
  if p.val.1 = p.val.2 then p.val.1.val else N + (Fintype.equivFin (UpperIndex N) p).val

theorem diagonalSamplingIndex_injective (N : ℕ) : Function.Injective (@diagonalSamplingIndex N) := by
  intro p q h
  unfold diagonalSamplingIndex at h
  split_ifs at h with hp hq hq
  · apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext h
    · exact hp.symm.trans ((Fin.ext h).trans hq)
  · have hlt := p.val.1.isLt
    omega
  · have hlt := q.val.1.isLt
    omega
  · exact (Fintype.equivFin (UpperIndex N)).injective (Fin.ext (Nat.add_left_cancel h))

theorem upperNatPair_injective (N : ℕ) :
    Function.Injective (fun p : UpperIndex N => (p.val.1.val, p.val.2.val)) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem infinitePi_injective_coordinates {I J S : Type*} [Fintype J] [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (f : J → I) (hf : Function.Injective f) :
    (Measure.infinitePi (fun _ : I => μ)).map (fun s j => s (f j)) = Measure.pi (fun _ : J => μ) := by
  have hi : iIndepFun (fun j (s : I → S) => s (f j)) (Measure.infinitePi (fun _ : I => μ)) :=
    (iIndepFun_infinitePi (fun _ : I => measurable_id)).precomp (g := f) hf
  have he := hi.map_fun_eq_pi_map (fun j => (measurable_pi_apply (f j)).aemeasurable)
  simpa only [Measure.infinitePi_map_eval] using he

theorem gueCoordinatesLaw_finiteVectors (N : ℕ) :
    gueCoordinatesLaw.map (fun s =>
      ((fun p : UpperIndex N => s.1 (diagonalSamplingIndex p)),
       (fun p : UpperIndex N => s.2 (p.val.1.val, p.val.2.val)))) =
      (Measure.pi (fun _ : UpperIndex N => gaussianReal 0 1)).prod
        (Measure.pi (fun _ : UpperIndex N => standardComplexGaussian)) := by
  rw [← infinitePi_injective_coordinates (gaussianReal 0 1)
    diagonalSamplingIndex (diagonalSamplingIndex_injective N),
    ← infinitePi_injective_coordinates standardComplexGaussian
      (fun p : UpperIndex N => (p.val.1.val, p.val.2.val)) (upperNatPair_injective N)]
  have hR : Measurable (fun (s : ℕ → ℝ) (p : UpperIndex N) => s (diagonalSamplingIndex p)) := by fun_prop
  have hC : Measurable (fun (s : ℕ × ℕ → ℂ) (p : UpperIndex N) => s (p.val.1.val, p.val.2.val)) := by fun_prop
  exact (Measure.map_prod_map _ _ hR hC).symm

def selectUpperCoordinates {N : ℕ} (p : UpperIndex N) (v : ℝ × ℂ) : ℂ :=
  if p.val.1 = p.val.2 then (v.1 : ℂ) else v.2

theorem measurable_selectUpperCoordinates {N : ℕ} (p : UpperIndex N) :
    Measurable (selectUpperCoordinates p) := by
  change Measurable (fun v : ℝ × ℂ => if p.val.1 = p.val.2 then (v.1 : ℂ) else v.2)
  split_ifs <;> fun_prop

theorem gueLaw_corner_upper_joint (N : ℕ) :
    (gueLaw.map (corner N)).map upperCoordinates = Measure.pi
      (fun p : UpperIndex N => ((gaussianReal 0 1).prod standardComplexGaussian).map (selectUpperCoordinates p)) := by
  have hm := (measurable_upperCoordinates N).comp (measurable_corner N)
  rw [gueLaw, Measure.map_map (measurable_corner N) measurable_gueFromCoordinates,
    Measure.map_map (measurable_upperCoordinates N) ((measurable_corner N).comp measurable_gueFromCoordinates)]
  let V : GUECoordinates → (UpperIndex N → ℝ) × (UpperIndex N → ℂ) := fun s =>
    ((fun p => s.1 (diagonalSamplingIndex p)), (fun p => s.2 (p.val.1.val, p.val.2.val)))
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℂ (UpperIndex N)
  let g : (UpperIndex N → ℝ × ℂ) → UpperIndex N → ℂ :=
    fun s p => selectUpperCoordinates p (s p)
  have he : upperCoordinates ∘ (corner N ∘ gueFromCoordinates) = g ∘ e.symm ∘ V := by
    funext s p
    change (gueFromCoordinates s).val p.val.1.val p.val.2.val =
      selectUpperCoordinates p (s.1 (diagonalSamplingIndex p), s.2 (p.val.1.val, p.val.2.val))
    by_cases hp : p.val.1 = p.val.2
    · simp [gueFromCoordinates, selectUpperCoordinates, diagonalSamplingIndex, hp]
    · have hlt : p.val.1.val < p.val.2.val := p.property.lt_of_ne hp
      simp [gueFromCoordinates, selectUpperCoordinates, hp, hlt, hlt.ne]
  rw [he, ← Measure.map_map (by dsimp [g]; exact Measurable.of_eval (fun p => by
      dsimp [selectUpperCoordinates]; split_ifs <;> fun_prop))
    (e.symm.measurable.comp (by dsimp [V]; fun_prop)),
    ← Measure.map_map e.symm.measurable (by dsimp [V]; fun_prop),
    gueCoordinatesLaw_finiteVectors]
  rw [(measurePreserving_arrowProdEquivProdArrow ℝ ℂ (UpperIndex N)
    (fun _ => gaussianReal 0 1) (fun _ => standardComplexGaussian)).symm.map_eq]
  exact Measure.pi_map_pi
    (μ := fun _ : UpperIndex N => (gaussianReal 0 1).prod standardComplexGaussian)
    (f := fun p => selectUpperCoordinates p)
    (fun p => (measurable_selectUpperCoordinates p).aemeasurable)

theorem gaussianHermitianLaw_diagonal_complex {N : ℕ} (i : Fin N) :
    (gaussianHermitianLaw N).map (fun A => A.val i i) =
      (gaussianReal 0 1).map Complex.ofReal := by
  have he : (fun A : Hermitian N => A.val i i) =
      Complex.ofReal ∘ (fun A : Hermitian N => (A.val i i).re) := by
    funext A
    apply Complex.ext
    · rfl
    · have hh := congrArg Complex.im (A.property.apply i i)
      change -(A.val i i).im = (A.val i i).im at hh
      change (A.val i i).im = 0
      linarith
  have hm : Measurable (fun A : Hermitian N => (A.val i i).re) :=
    Complex.continuous_re.measurable.comp ((measurable_matrixEntry i i).comp measurable_subtype_coe)
  rw [he, ← Measure.map_map (by fun_prop) hm, gaussianHermitianLaw_diagonal]

theorem selectUpperCoordinates_map {N : ℕ} (p : UpperIndex N) :
    ((gaussianReal 0 1).prod standardComplexGaussian).map (selectUpperCoordinates p) =
      if p.val.1 = p.val.2 then (gaussianReal 0 1).map Complex.ofReal else standardComplexGaussian := by
  change Measure.map (fun v : ℝ × ℂ => if p.val.1 = p.val.2 then (v.1 : ℂ) else v.2) _ = _
  by_cases hp : p.val.1 = p.val.2
  · simp only [hp, ite_true]
    change Measure.map (Complex.ofReal ∘ (Prod.fst : ℝ × ℂ → ℝ)) _ = _
    rw [← Measure.map_map (by fun_prop) measurable_fst]
    simp
  · simp [hp]

theorem gaussianHermitianLaw_upper_joint (N : ℕ) :
    (gaussianHermitianLaw N).map upperCoordinates = Measure.pi
      (fun p : UpperIndex N => ((gaussianReal 0 1).prod standardComplexGaussian).map (selectUpperCoordinates p)) := by
  have hm (p : UpperIndex N) : Measurable (fun A : Hermitian N => A.val p.val.1 p.val.2) :=
    (measurable_matrixEntry p.val.1 p.val.2).comp measurable_subtype_coe
  have he := (gaussianHermitian_upper_independent N).map_fun_eq_pi_map
    (fun (p : UpperIndex N) => (hm p).aemeasurable)
  change (gaussianHermitianLaw N).map upperCoordinates = _ at he
  rw [he]
  congr 1
  funext p
  rw [selectUpperCoordinates_map]
  by_cases hp : p.val.1 = p.val.2
  · simp only [hp, ite_true]
    exact gaussianHermitianLaw_diagonal_complex p.val.2
  · simp only [hp, ite_false]
    exact gaussianHermitianLaw_offDiagonal p.val.1 p.val.2 hp

/-- The independent coordinate construction and the invariant isotropic
Gaussian construction give exactly the same finite GUE law. -/
theorem gueLaw_corner_eq_gaussianHermitianLaw (N : ℕ) :
    gueLaw.map (corner N) = gaussianHermitianLaw N := by
  apply ((measurable_upperCoordinates N).measurableEmbedding (upperCoordinates_injective N)).map_injective
  rw [gueLaw_corner_upper_joint, gaussianHermitianLaw_upper_joint]

theorem gueLaw_invariant : InfiniteInvariant gueLaw := by
  intro N
  rw [gueLaw_corner_eq_gaussianHermitianLaw]
  exact gaussianHermitianLaw_invariant N

end OV.MatrixModel
