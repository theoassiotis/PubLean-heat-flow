module

public import OV.HuaPickrellCanonicalApplications
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Independent-entry coordinates on finite Hermitian matrices

Diagonal entries are real, and each strict upper entry is one complex coordinate.
The lower entries are their conjugates. The full coordinate homeomorphism is
proved, including the empty matrix.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace OV.MatrixModel

abbrev StrictUpperIndex (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}
abbrev HermitianEntryCoordinates (N : ℕ) := (Fin N → ℝ) × (StrictUpperIndex N → ℂ)

def fromEntryCoordinates {N : ℕ} (c : HermitianEntryCoordinates N) : Hermitian N :=
  ⟨Matrix.of (fun i j => if h : i = j then (c.1 i : ℂ)
    else if hij : i < j then c.2 ⟨(i,j), hij⟩ else star (c.2 ⟨(j,i), by change j < i; omega⟩)), by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases he : i = j
    · subst j; simp
    · by_cases hij : i < j
      · have hji : ¬ j < i := by omega
        simp [he, Ne.symm he, hij, hji]
      · have hji : j < i := by omega
        simp [he, Ne.symm he, hij, hji]⟩

def entryCoordinates {N : ℕ} (A : Hermitian N) : HermitianEntryCoordinates N :=
  (fun i => (A.val i i).re, fun p => A.val p.val.1 p.val.2)

@[simp] theorem fromEntryCoordinates_diagonal {N : ℕ} (c : HermitianEntryCoordinates N) (i : Fin N) :
    (fromEntryCoordinates c).val i i = (c.1 i : ℂ) := by simp [fromEntryCoordinates]

@[simp] theorem fromEntryCoordinates_upper {N : ℕ} (c : HermitianEntryCoordinates N) (p : StrictUpperIndex N) :
    (fromEntryCoordinates c).val p.val.1 p.val.2 = c.2 p := by
  simp [fromEntryCoordinates, p.property, ne_of_lt p.property]

@[simp] theorem entryCoordinates_fromEntryCoordinates {N : ℕ} (c : HermitianEntryCoordinates N) :
    entryCoordinates (fromEntryCoordinates c) = c := by
  apply Prod.ext <;> funext i <;> simp [entryCoordinates]

theorem hermitian_diagonal_real {N : ℕ} (A : Hermitian N) (i : Fin N) :
    ((A.val i i).re : ℂ) = A.val i i := by
  have he := A.property.apply i i
  have hi : -(A.val i i).im = (A.val i i).im := by simpa using congrArg Complex.im he
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    linarith

@[simp] theorem fromEntryCoordinates_entryCoordinates {N : ℕ} (A : Hermitian N) :
    fromEntryCoordinates (entryCoordinates A) = A := by
  apply Subtype.ext
  ext i j
  by_cases he : i = j
  · subst j
    simpa only [fromEntryCoordinates_diagonal, entryCoordinates] using hermitian_diagonal_real A i
  · by_cases hij : i < j
    · simp [fromEntryCoordinates, entryCoordinates, he, hij]
    · have hji : j < i := by omega
      simpa only [fromEntryCoordinates, entryCoordinates, Matrix.of_apply, dite_eq_right he, dite_eq_right hij] using
        (A.property.apply i j)

theorem continuous_fromEntryCoordinates (N : ℕ) : Continuous (@fromEntryCoordinates N) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  dsimp only [fromEntryCoordinates, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem continuous_entryCoordinates (N : ℕ) : Continuous (@entryCoordinates N) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact Complex.continuous_re.comp
      ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val))
  · apply continuous_pi
    intro p
    exact (continuous_apply p.val.2).comp ((continuous_apply p.val.1).comp continuous_subtype_val)

def entryCoordinatesHomeomorph (N : ℕ) : Hermitian N ≃ₜ HermitianEntryCoordinates N where
  toFun := entryCoordinates
  invFun := fromEntryCoordinates
  left_inv := fromEntryCoordinates_entryCoordinates
  right_inv := entryCoordinates_fromEntryCoordinates
  continuous_toFun := continuous_entryCoordinates N
  continuous_invFun := continuous_fromEntryCoordinates N

noncomputable def entryCoordinatesMeasurableEquiv (N : ℕ) : Hermitian N ≃ᵐ HermitianEntryCoordinates N :=
  (entryCoordinatesHomeomorph N).toMeasurableEquiv

/-- Product Lebesgue measure for the real diagonal and complex strict upper
entries, with the usual planar normalization for every complex coordinate. -/
noncomputable def hermitianEntryVolume (N : ℕ) : Measure (HermitianEntryCoordinates N) :=
  (volume : Measure (Fin N → ℝ)).prod (volume : Measure (StrictUpperIndex N → ℂ))

instance hermitianEntryVolume_sigmaFinite (N : ℕ) : SigmaFinite (hermitianEntryVolume N) := by
  unfold hermitianEntryVolume
  infer_instance

noncomputable def hermitianLebesgue (N : ℕ) : Measure (Hermitian N) :=
  (hermitianEntryVolume N).map fromEntryCoordinates

theorem hermitianLebesgue_map_entryCoordinates (N : ℕ) :
    (hermitianLebesgue N).map entryCoordinates = hermitianEntryVolume N := by
  rw [hermitianLebesgue, Measure.map_map (continuous_entryCoordinates N).measurable
    (continuous_fromEntryCoordinates N).measurable]
  have he : entryCoordinates ∘ fromEntryCoordinates = (id : HermitianEntryCoordinates N → _) :=
    funext entryCoordinates_fromEntryCoordinates
  rw [he, Measure.map_id]

instance hermitianLebesgue_sigmaFinite (N : ℕ) : SigmaFinite (hermitianLebesgue N) := by
  apply SigmaFinite.of_map (hermitianLebesgue N) (continuous_entryCoordinates N).measurable.aemeasurable
  rw [hermitianLebesgue_map_entryCoordinates]
  change SigmaFinite ((volume : Measure (Fin N → ℝ)).prod (volume : Measure (StrictUpperIndex N → ℂ)))
  infer_instance

theorem lintegral_hermitianLebesgue (N : ℕ) (f : Hermitian N → ℝ≥0∞) :
    ∫⁻ A, f A ∂hermitianLebesgue N = ∫⁻ c, f (fromEntryCoordinates c) ∂hermitianEntryVolume N :=
  (entryCoordinatesMeasurableEquiv N).symm.measurableEmbedding.lintegral_map f

end OV.MatrixModel
