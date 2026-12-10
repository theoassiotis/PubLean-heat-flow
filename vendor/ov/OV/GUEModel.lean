module

public import OV.GaussianArrayModel

/-! # The Gaussian Unitary Ensemble coordinates in equation (8)

Diagonal coordinates are real N(0,1), upper triangular coordinates are standard
complex Gaussians with E|z|^2=1, and lower coordinates are their conjugates.
All coordinates used in this construction are independent.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OV.MatrixModel

abbrev GUECoordinates := (ℕ → ℝ) × (ℕ × ℕ → ℂ)

def gueFromCoordinates (s : GUECoordinates) : InfiniteHermitian :=
  ⟨fun i j => if i = j then (s.1 i : ℂ) else if i < j then s.2 (i, j) else star (s.2 (j, i)), by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases he : i = j
    · subst j
      simp only [ite_true]
      simp
    · rcases lt_or_gt_of_ne he with h | h
      · simp [he, Ne.symm he, h, not_lt.mpr h.le]
      · simp [he, Ne.symm he, h, not_lt.mpr h.le]⟩

theorem measurable_gueFromCoordinates : Measurable gueFromCoordinates := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  dsimp [gueFromCoordinates]
  split_ifs <;> fun_prop

noncomputable def gueCoordinatesLaw : Measure GUECoordinates :=
  (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)).prod
    (Measure.infinitePi (fun _ : ℕ × ℕ => standardComplexGaussian))

instance gueCoordinatesLaw_probability : IsProbabilityMeasure gueCoordinatesLaw := by
  unfold gueCoordinatesLaw
  infer_instance

noncomputable def gueLaw : Measure InfiniteHermitian :=
  gueCoordinatesLaw.map gueFromCoordinates

instance gueLaw_probability : IsProbabilityMeasure gueLaw := by
  unfold gueLaw
  infer_instance

theorem gueCoordinatesLaw_diagonal_map (i : ℕ) :
    gueCoordinatesLaw.map (fun s => s.1 i) = gaussianReal 0 1 := by
  have he : (fun s : GUECoordinates => s.1 i) = (fun v : ℕ → ℝ => v i) ∘ Prod.fst := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), gueCoordinatesLaw,
    Measure.map_fst_prod]
  simp only [measure_univ, one_smul]
  exact Measure.infinitePi_map_eval _ i

theorem gueCoordinatesLaw_upper_map (i j : ℕ) :
    gueCoordinatesLaw.map (fun s => s.2 (i, j)) = standardComplexGaussian := by
  have he : (fun s : GUECoordinates => s.2 (i, j)) =
      (fun v : ℕ × ℕ → ℂ => v (i, j)) ∘ Prod.snd := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), gueCoordinatesLaw,
    Measure.map_snd_prod]
  simp only [measure_univ, one_smul]
  exact Measure.infinitePi_map_eval _ (i, j)

theorem gueLaw_diagonal_map (i : ℕ) :
    gueLaw.map (fun A => (A.val i i).re) = gaussianReal 0 1 := by
  have hm : Measurable (fun A : InfiniteHermitian => (A.val i i).re) :=
    Complex.continuous_re.measurable.comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply i).comp measurable_subtype_coe))
  rw [gueLaw, Measure.map_map hm measurable_gueFromCoordinates]
  convert gueCoordinatesLaw_diagonal_map i using 1
  congr 1
  funext s
  simp [gueFromCoordinates]

theorem gueLaw_upper_map {i j : ℕ} (hij : i < j) :
    gueLaw.map (fun A => A.val i j) = standardComplexGaussian := by
  have hm : Measurable (fun A : InfiniteHermitian => A.val i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  rw [gueLaw, Measure.map_map hm measurable_gueFromCoordinates]
  convert gueCoordinatesLaw_upper_map i j using 1
  congr 1
  funext s
  simp [gueFromCoordinates, hij, hij.ne]

/-- Independent GUE and both independent rank-one families. -/
noncomputable def equation8InputLaw :
    Measure (InfiniteHermitian × ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ))) :=
  gueLaw.prod gaussianSignedFamilyLaw

instance equation8InputLaw_probability : IsProbabilityMeasure equation8InputLaw := by
  unfold equation8InputLaw
  infer_instance

/-- The concrete equation (8) probability measure. Series convergence is proved
separately below; this definition introduces no boundary classification input. -/
noncomputable def equation8Law (ω : Parameters) : ProbabilityMeasure InfiniteHermitian :=
  ⟨equation8InputLaw.map (fun s => equation8 ω s.1 s.2.1 s.2.2),
    by infer_instance⟩

theorem equation8InputLaw_ae_series_converge (ω : Parameters) :
    ∀ᵐ s ∂equation8InputLaw, ∀ i j,
      Tendsto (fun n => rankOnePartial ω.pos s.2.1 n i j) atTop
        (𝓝 ((rankOneSeries ω.pos s.2.1).val i j)) ∧
      Tendsto (fun n => rankOnePartial ω.neg s.2.2 n i j) atTop
        (𝓝 ((rankOneSeries ω.neg s.2.2).val i j)) := by
  exact (measurePreserving_snd (μ := gueLaw) (ν := gaussianSignedFamilyLaw)).quasiMeasurePreserving.ae
    (equation8_ae_series_converge ω)

end OV.MatrixModel
