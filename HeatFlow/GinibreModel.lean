module

public import HeatFlow.Ginibre
public import HeatFlow.GaussianPolynomialMoments
public import HeatFlow.GaussianUniqueness
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace HeatFlow

/-- The paper's per-entry complex variance. -/
def ginibreVariance (N : Size) : NNReal := ⟨1 / ((N : ℕ) : ℝ), by positivity⟩

/-- Independent circular complex Gaussian entries of variance `1/N`. -/
def ginibreEntryLaw (N : Size) : Measure ((Fin (N : ℕ) × Fin (N : ℕ)) → ℂ) :=
  Measure.pi (fun _ => circularGaussian (ginibreVariance N))

instance ginibreEntryLaw_probability (N : Size) : IsProbabilityMeasure (ginibreEntryLaw N) := by
  unfold ginibreEntryLaw
  infer_instance

/-- Reshape a flat array without changing any entry. -/
def ginibreMatrix (N : Size) : ((Fin (N : ℕ) × Fin (N : ℕ)) → ℂ) → Mat N :=
  matrixOfEntryArrayRealCLM N

@[simp] theorem ginibreEntryLaw_map_eval (N : Size) (ij : Fin (N : ℕ) × Fin (N : ℕ)) :
    (ginibreEntryLaw N).map (fun a => a ij) = circularGaussian (ginibreVariance N) :=
  (measurePreserving_eval (fun _ : Fin (N : ℕ) × Fin (N : ℕ) =>
    circularGaussian (ginibreVariance N)) ij).map_eq

private theorem integral_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Size) (ij : Fin (N : ℕ) × Fin (N : ℕ)) (f : ℂ → E)
    (hf : AEStronglyMeasurable f (circularGaussian (ginibreVariance N))) :
    (∫ a, f (a ij) ∂ginibreEntryLaw N) = ∫ z, f z ∂circularGaussian (ginibreVariance N) := by
  have hm := ginibreEntryLaw_map_eval N ij
  have hf' : AEStronglyMeasurable f ((ginibreEntryLaw N).map (fun a => a ij)) := by
    rw [hm]
    exact hf
  rw [← integral_map (measurable_pi_apply ij).aemeasurable hf', hm]

/-- The Ginibre contract is realized by an explicit finite product law. -/
theorem ginibreMatrix_ginibre (N : Size) : Ginibre (ginibreEntryLaw N) N (ginibreMatrix N) where
  measurable := (matrixOfEntryArrayRealCLM N).continuous.measurable
  independent_entries := by
    exact iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  entry_real_gaussian i j := by
    change IsGaussian ((ginibreEntryLaw N).map (fun a => a (i, j)))
    rw [ginibreEntryLaw_map_eval]
    infer_instance
  centered i j := by
    change (∫ a, a (i, j) ∂ginibreEntryLaw N) = 0
    rw [integral_entry N (i, j) (fun z : ℂ => z) continuous_id.aestronglyMeasurable]
    exact integral_circularGaussian_id _
  variance i j := by
    change (∫ a, ‖a (i, j)‖ ^ 2 ∂ginibreEntryLaw N) = _
    rw [integral_entry N (i, j) (fun z => ‖z‖ ^ 2)
      (continuous_norm.pow 2).aestronglyMeasurable, integral_circularGaussian_norm_sq]
    rfl
  pseudocovariance i j := by
    change (∫ a, (a (i, j)) ^ 2 ∂ginibreEntryLaw N) = 0
    rw [integral_entry N (i, j) (fun z => z ^ 2)
      (continuous_id.pow 2).aestronglyMeasurable]
    exact integral_circularGaussian_sq _

/-- The canonical finite Ginibre probability measure on matrices. -/
def ginibreLaw (N : Size) : Measure (Mat N) := (ginibreEntryLaw N).map (ginibreMatrix N)

instance ginibreLaw_probability (N : Size) : IsProbabilityMeasure (ginibreLaw N) := by
  unfold ginibreLaw
  infer_instance

instance ginibreLaw_isGaussian (N : Size) : IsGaussian (ginibreLaw N) :=
  (ginibreMatrix_ginibre N).isGaussian_matrix

/-- The entrywise contract fixes the finite Ginibre law, with no cross-size assumption. -/
theorem Ginibre.map_eq_ginibreLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {G : Ω → Mat N} (h : Ginibre P N G) :
    P.map G = ginibreLaw N :=
  h.toEllipticGaussian.map_eq (ginibreMatrix_ginibre N).toEllipticGaussian

end HeatFlow
