module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Topology
namespace HeatFlow

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The exact orthogonal interpolation map for two independent real Gaussian vectors. -/
def gaussianPairRotation (θ : ℝ) (p : E × E) : E × E :=
  (Real.cos θ • p.1 + Real.sin θ • p.2,
    (-Real.sin θ) • p.1 + Real.cos θ • p.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The literal pair rotation is the pinned real continuous linear rotation. -/
theorem gaussianPairRotation_eq_clm (θ : ℝ) :
    gaussianPairRotation E θ = (ContinuousLinearMap.rotation θ : E × E →L[ℝ] E × E) := by
  funext p
  simp only [gaussianPairRotation, ContinuousLinearMap.rotation_apply]

/-- Two independent standard real Gaussian vectors retain their full product law under orthogonal rotation. -/
theorem map_gaussianPairRotation_stdGaussian_prod (θ : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map (gaussianPairRotation E θ) =
      (stdGaussian E).prod (stdGaussian E) := by
  rw [gaussianPairRotation_eq_clm]
  exact IsGaussian.map_rotation_eq_self (by simp) θ

/-- Measure-preserving form used to interpolate observables on the actual independent product space. -/
theorem measurePreserving_gaussianPairRotation_stdGaussian_prod (θ : ℝ) :
    MeasurePreserving (gaussianPairRotation E θ)
      ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) where
  measurable := by rw [gaussianPairRotation_eq_clm]; exact (ContinuousLinearMap.rotation θ).continuous.measurable
  map_eq := map_gaussianPairRotation_stdGaussian_prod E θ

/-- A continuous real linear functional of the standard Gaussian has exactly its squared operator norm as variance. -/
theorem map_stdGaussian_strongDual (L : E →L[ℝ] ℝ) :
    (stdGaussian E).map L = gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal]
  simp only [integral_strongDual_stdGaussian, variance_dual_stdGaussian]

/-- Exact conditional linear Laplace integral on the actual finite-dimensional standard Gaussian. -/
theorem integral_exp_strongDual_stdGaussian (L : E →L[ℝ] ℝ) (t : ℝ) :
    (∫ y, Real.exp (t * L y) ∂stdGaussian E) = Real.exp (t ^ 2 * ‖L‖ ^ 2 / 2) := by
  have hL : HasLaw L (gaussianReal 0 (‖L‖ ^ 2).toNNReal) (stdGaussian E) :=
    ⟨L.continuous.measurable.aemeasurable, map_stdGaussian_strongDual E L⟩
  have h := mgf_gaussianReal hL t
  simpa only [mgf, zero_mul, mul_zero, zero_add, Real.coe_toNNReal _ (sq_nonneg _), mul_comm] using h

/-- The exact linear Laplace integral is genuinely integrable for every real parameter. -/
theorem integrable_exp_strongDual_stdGaussian (L : E →L[ℝ] ℝ) (t : ℝ) :
    Integrable (fun y => Real.exp (t * L y)) (stdGaussian E) := by
  have h := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal) t
  rw [← map_stdGaussian_strongDual E L] at h
  exact h.comp_measurable L.continuous.measurable

end HeatFlow
