module

public import HeatFlow.Definitions
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Finite moments of entries of the jointly real Gaussian matrix law of Eq. (1).
These results follow from the Gaussian law, rather than from the moment equalities
in the definition, whose Bochner integrals alone do not assert integrability. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HeatFlow

/-- A matrix entry, viewed as a real continuous linear map to the complex plane. -/
def matrixEntryRealCLM (N : Size) (i j : Fin (N : ℕ)) : Mat N →L[ℝ] ℂ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply_apply i j

@[simp] theorem matrixEntryRealCLM_apply (N : Size) (i j : Fin (N : ℕ)) (A : Mat N) :
    matrixEntryRealCLM N i j A = A i j := rfl

/-- A measurable random matrix with Gaussian pushforward has a probability source measure. -/
theorem EllipticGaussian.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) : IsProbabilityMeasure P := by
  have : IsGaussian (P.map X) := h.jointly_real_gaussian
  exact Measure.isProbabilityMeasure_of_map h.measurable.aemeasurable

/-- Every complex entry has a Gaussian law on its underlying real vector space. -/
theorem EllipticGaussian.isGaussian_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (i j : Fin (N : ℕ)) :
    IsGaussian (P.map (fun ω => X ω i j)) := by
  have : IsGaussian (P.map X) := h.jointly_real_gaussian
  change IsGaussian (P.map (matrixEntryRealCLM N i j ∘ X))
  rw [← Measure.map_map (matrixEntryRealCLM N i j).continuous.measurable h.measurable]
  exact isGaussian_map_of_measurable (matrixEntryRealCLM N i j).continuous.measurable

/-- Every matrix entry belongs to every finite `Lᵖ`. -/
theorem EllipticGaussian.memLp_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (p : ℝ≥0∞) (hp : p ≠ ∞)
    (i j : Fin (N : ℕ)) : MemLp (fun ω => X ω i j) p P := by
  have : IsGaussian (P.map (fun ω => X ω i j)) := h.isGaussian_entry i j
  exact (IsGaussian.memLp_id (P.map (fun ω => X ω i j)) p hp).comp_of_map
    h.measurable.eval_matrix.aemeasurable

/-- Every matrix entry is Bochner integrable. -/
theorem EllipticGaussian.integrable_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (i j : Fin (N : ℕ)) :
    Integrable (fun ω => X ω i j) P :=
  memLp_one_iff_integrable.mp (h.memLp_entry 1 (by simp) i j)

/-- All unconjugated quadratic entry products are integrable, including repeated indices. -/
theorem EllipticGaussian.integrable_entry_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (i j k l : Fin (N : ℕ)) :
    Integrable (fun ω => X ω i j * X ω k l) P :=
  (h.memLp_entry 2 (by simp) i j).integrable_mul (h.memLp_entry 2 (by simp) k l)

/-- All conjugated quadratic entry products are integrable, including repeated indices. -/
theorem EllipticGaussian.integrable_entry_mul_star {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (i j k l : Fin (N : ℕ)) :
    Integrable (fun ω => X ω i j * star (X ω k l)) P :=
  (h.memLp_entry 2 (by simp) i j).integrable_mul (h.memLp_entry 2 (by simp) k l).star

end HeatFlow
