module

public import HeatFlow.HermitianTraceLipschitz
public import HeatFlow.ConditionalGinibreInputs
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A named, explicitly conditional Gaussian concentration input and its exact
canonical GUE consequence. The analytic concentration proposition is not proved here. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OV.MatrixModel
open scoped NNReal
namespace HeatFlow

/-- Gaussian concentration with the sharp
real Hilbert space normalization, expressed as a proposition. -/
def FiniteGaussianLipschitzConcentration : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : ℝ≥0) (f : E → ℝ), LipschitzWith L f →
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂stdGaussian E) (L^2) (stdGaussian E)

/-- Lipschitz observables of a finite-dimensional Gaussian are intrinsically integrable. -/
theorem integrable_stdGaussian_lipschitz
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : ℝ≥0) (f : E → ℝ) (hf : LipschitzWith L f) : Integrable f (stdGaussian E) := by
  have hi : Integrable (fun x : E => (L : ℝ) * ‖x‖ + ‖f 0‖) (stdGaussian E) :=
    (IsGaussian.integrable_id.norm.const_mul (L : ℝ)).add (integrable_const _)
  apply hi.mono' hf.continuous.aestronglyMeasurable
  apply ae_of_all
  intro x
  have h := hf.dist_le_mul x 0
  simp only [dist_eq_norm, sub_zero] at h
  exact (norm_le_norm_sub_add (f x) (f 0)).trans (add_le_add h (le_refl _))

/-- Centering at the actual expectation converts a sub-Gaussian MGF bound at
`t=2` into the exact exponential moment needed for the determinant estimate. -/
theorem integral_exp_two_le_of_centered_subgaussian
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (c : ℝ≥0)
    (h : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂μ) c μ) :
    (∫ x, Real.exp (2 * f x) ∂μ) ≤
      Real.exp (2 * (∫ y, f y ∂μ) + 2 * (c : ℝ)) := by
  let a := ∫ y, f y ∂μ
  have heq (x) : Real.exp (2 * f x) =
      Real.exp (2*a) * Real.exp (2*(f x-a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [heq]
  rw [integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left (h.mgf_le 2) (Real.exp_pos (2*a)).le
  change Real.exp (2*a) * (∫ x, Real.exp (2*(f x-a)) ∂μ) ≤ _ at hh
  convert hh using 1
  rw [← Real.exp_add]
  congr 1
  ring

/-- The intrinsic exponential integrability supplied by the same centered input. -/
theorem integrable_exp_two_of_centered_subgaussian
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (c : ℝ≥0)
    (h : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂μ) c μ) :
    Integrable (fun x => Real.exp (2*f x)) μ := by
  apply ((h.integrable_exp_mul 2).const_mul (Real.exp (2*(∫ y, f y ∂μ)))).congr
  apply ae_of_all
  intro x
  change Real.exp (2*(∫ y, f y ∂μ)) * Real.exp (2*(f x-∫ y, f y ∂μ)) = Real.exp (2*f x)
  rw [← Real.exp_add]
  congr 1
  ring

/-- The literal OV Hermitian law is the pushforward of its actual standard Gaussian coordinates. -/
theorem gaussianHermitianLaw_eq_map_stdGaussian (n : ℕ) :
    gaussianHermitianLaw n = (stdGaussian (EuclideanSpace ℂ (Fin n × Fin n))).map
      (fun v => hermitianPart (matrixOfVector v)) := by
  rw [gaussianHermitianLaw, isotropicGaussianMatrixLaw, Measure.map_map
    (measurable_hermitianPart n) (measurable_matrixOfVector n)]
  rfl

/-- The actual deformed regularized trace has a finite expectation without
assuming the concentration proposition. -/
theorem integrable_regularizedTrace_deformedFiniteGUE
    (N : Size) (A : Hermitian (N : ℕ)) (s T : ℝ) (hs : 0 ≤ s) (z : ℂ) :
    Integrable (fun H => hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H))
      (gaussianHermitianLaw (N : ℕ)) := by
  have hm : Measurable (fun v : EuclideanSpace ℂ (Fin (N : ℕ) × Fin (N : ℕ)) =>
      hermitianPart (matrixOfVector v)) :=
    (measurable_hermitianPart _).comp (measurable_matrixOfVector _)
  have hc : Continuous (fun H => hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H)) :=
    (continuous_hermitianRegularizedLogTrace (N : ℕ) T z).comp (continuous_deformedFiniteGUE N A s)
  rw [gaussianHermitianLaw_eq_map_stdGaussian,
    integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable]
  exact integrable_stdGaussian_lipschitz _ _
    (gueRegularizedTraceCoordinates_lipschitz N A s T hs z)

/-- Actual deformed GUE concentration, conditional only on the displayed generic
finite-dimensional Gaussian Lipschitz concentration proposition. -/
theorem integral_exp_regularizedTrace_deformedFiniteGUE_of_gaussian_concentration
    (hGaussian : FiniteGaussianLipschitzConcentration)
    (N : Size) (A : Hermitian (N : ℕ)) (s T : ℝ) (hs : 0 ≤ s) (z : ℂ) :
    (∫ H, Real.exp (2 * hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H))
      ∂gaussianHermitianLaw (N : ℕ)) ≤
    Real.exp (2 * (∫ H, hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H)
      ∂gaussianHermitianLaw (N : ℕ)) + 2*s*Real.exp (2*T)) := by
  let f := gueRegularizedTraceCoordinates N A s T z
  let L : ℝ≥0 := ⟨Real.sqrt s * Real.exp T, by positivity⟩
  have hsub := hGaussian _ L f (gueRegularizedTraceCoordinates_lipschitz N A s T hs z)
  have h := integral_exp_two_le_of_centered_subgaussian _ f (L^2) hsub
  have hL : ((L^2 : ℝ≥0) : ℝ) = s * Real.exp (2*T) := by
    change (Real.sqrt s * Real.exp T)^2 = _
    rw [mul_pow, Real.sq_sqrt hs]
    have he : (Real.exp T)^2 = Real.exp (2*T) := by
      simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul T 2).symm
    rw [he]
  rw [hL] at h
  have hm : Measurable (fun v : EuclideanSpace ℂ (Fin (N : ℕ) × Fin (N : ℕ)) =>
      hermitianPart (matrixOfVector v)) :=
    (measurable_hermitianPart _).comp (measurable_matrixOfVector _)
  have hc : Continuous (fun H => hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H)) :=
    (continuous_hermitianRegularizedLogTrace (N : ℕ) T z).comp (continuous_deformedFiniteGUE N A s)
  have hec : Continuous (fun H => Real.exp (2 * hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H))) :=
    Real.continuous_exp.comp (continuous_const.mul hc)
  rw [gaussianHermitianLaw_eq_map_stdGaussian,
    integral_map hm.aemeasurable hec.aestronglyMeasurable,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simpa only [f, gueRegularizedTraceCoordinates, mul_assoc] using h

namespace Conditional
/-- The canonical GUE estimate for every set of spectral parameters follows
from the single explicitly named analytic concentration input. -/
theorem canonicalGUETraceExponentialEstimate_of_gaussian_concentration
    (hGaussian : FiniteGaussianLipschitzConcentration) (K : Set ℂ) :
    CanonicalGUETraceExponentialEstimate K := by
  intro N T _ z _
  simpa only [mul_one, one_mul] using
    integral_exp_regularizedTrace_deformedFiniteGUE_of_gaussian_concentration
      hGaussian N (zeroHermitianSource N) 1 T zero_le_one z
end Conditional
end HeatFlow
