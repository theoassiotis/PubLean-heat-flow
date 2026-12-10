module

public import HeatFlow.Definitions

import Mathlib.Tactic.Ring

/-! Scalar changes of the jointly real Gaussian matrix law of Eq. (1).
Complex scalar multiplication is a real continuous linear map. In particular,
zero scalars and the boundary covariance parameters require no exception. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace HeatFlow

/-- Complex scalar multiplication of matrices, regarded as a real continuous linear map. -/
def matrixComplexSMulRealCLM (N : Size) (u : ℂ) : Mat N →L[ℝ] Mat N where
  toFun A := u • A
  map_add' A B := smul_add u A B
  map_smul' r A := smul_comm u r A
  cont := continuous_const_smul u

@[simp] theorem matrixComplexSMulRealCLM_apply (N : Size) (u : ℂ) (A : Mat N) :
    matrixComplexSMulRealCLM N u A = u • A := rfl

@[simp] theorem matrixComplexSMulRealCLM_apply_apply (N : Size) (u : ℂ) (A : Mat N)
    (i j : Fin (N : ℕ)) : matrixComplexSMulRealCLM N u A i j = u * A i j := rfl

/-- The conjugated second moment scales by the squared complex norm.
The integral identity itself needs no moment or integrability hypotheses. -/
theorem integral_complex_mul_mul_star {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (u : ℂ) (f g : Ω → ℂ) :
    (∫ ω, (u * f ω) * star (u * g ω) ∂P) =
      (Complex.normSq u : ℂ) * ∫ ω, f ω * star (g ω) ∂P := by
  have hpoint (ω : Ω) : (u * f ω) * star (u * g ω) =
      (Complex.normSq u : ℂ) * (f ω * star (g ω)) := by
    rw [show (Complex.normSq u : ℂ) = u * star u from (Complex.mul_conj u).symm]
    simp only [star_mul]
    ring
  simp_rw [hpoint]
  exact integral_const_mul _ _

/-- The unconjugated second moment scales by the square of the complex scalar. -/
theorem integral_complex_mul_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (u : ℂ) (f g : Ω → ℂ) :
    (∫ ω, (u * f ω) * (u * g ω) ∂P) =
      u ^ 2 * ∫ ω, f ω * g ω ∂P := by
  have hpoint (ω : Ω) : (u * f ω) * (u * g ω) = u ^ 2 * (f ω * g ω) := by ring
  simp_rw [hpoint]
  exact integral_const_mul _ _

/-- Scaling an elliptic Gaussian matrix changes its two covariance parameters by
`s ↦ |u|²s` and `c ↦ u²c`, including `u = 0`. -/
theorem EllipticGaussian.smul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (u : ℂ) :
    EllipticGaussian P N (Complex.normSq u * s) (u ^ 2 * c)
      (fun ω i j => u * X ω i j) where
  measurable := by
    change Measurable (matrixComplexSMulRealCLM N u ∘ X)
    exact (matrixComplexSMulRealCLM N u).continuous.measurable.comp h.measurable
  jointly_real_gaussian := by
    have : IsGaussian (P.map X) := h.jointly_real_gaussian
    change IsGaussian (P.map (matrixComplexSMulRealCLM N u ∘ X))
    rw [← Measure.map_map (matrixComplexSMulRealCLM N u).continuous.measurable h.measurable]
    exact isGaussian_map_of_measurable (matrixComplexSMulRealCLM N u).continuous.measurable
  centered i j := by
    rw [integral_const_mul, h.centered, mul_zero]
  covariance i j k l := by
    rw [integral_complex_mul_mul_star, h.covariance]
    simp only [Complex.ofReal_mul]
    ring
  pseudocovariance i j k l := by
    rw [integral_complex_mul_mul, h.pseudocovariance]
    ring

/-- A complex rotation preserves `s` and rotates the pseudocovariance by `u²`. -/
theorem EllipticGaussian.rotate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (u : ℂ) (hu : ‖u‖ = 1) :
    EllipticGaussian P N s (u ^ 2 * c) (fun ω i j => u * X ω i j) := by
  simpa only [Complex.normSq_eq_norm_sq, hu, one_pow, one_mul] using h.smul u

end HeatFlow
