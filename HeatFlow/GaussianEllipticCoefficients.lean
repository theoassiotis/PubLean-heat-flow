module

public import HeatFlow.GaussianStein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A canonical real-linear construction of a scalar elliptic complex Gaussian.
The covariance identities below require the strict admissibility `‖κ‖ < σ`.
No nondegenerate density is asserted at the boundary.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OV.MatrixModel

namespace HeatFlow

/-- Positive real coefficient in the circular-to-elliptic construction. -/
def ellipticScalarA (σ : ℝ) (κ : ℂ) : ℝ :=
  Real.sqrt ((σ + Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2)) / 2)

/-- Complex coefficient that sets the pseudocovariance. -/
def ellipticScalarB (σ : ℝ) (κ : ℂ) : ℂ :=
  κ / (2 * (ellipticScalarA σ κ : ℂ))

theorem ellipticScalar_sigma_pos (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) : 0 < σ :=
  lt_of_le_of_lt (norm_nonneg κ) h

theorem ellipticScalar_discriminant_pos (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) :
    0 < σ ^ 2 - ‖κ‖ ^ 2 := by
  have := norm_nonneg κ
  nlinarith

theorem ellipticScalarA_pos (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) :
    0 < ellipticScalarA σ κ := by
  apply Real.sqrt_pos.mpr
  have := ellipticScalar_sigma_pos σ κ h
  have := Real.sqrt_nonneg (σ ^ 2 - ‖κ‖ ^ 2)
  linarith

theorem ellipticScalarA_sq (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) :
    ellipticScalarA σ κ ^ 2 = (σ + Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2)) / 2 := by
  apply Real.sq_sqrt
  have := ellipticScalar_sigma_pos σ κ h
  have := Real.sqrt_nonneg (σ ^ 2 - ‖κ‖ ^ 2)
  linarith

theorem ellipticScalar_pseudocovariance (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) :
    2 * (ellipticScalarA σ κ : ℂ) * ellipticScalarB σ κ = κ := by
  have ha : (ellipticScalarA σ κ : ℂ) ≠ 0 := by
    exact_mod_cast (ellipticScalarA_pos σ κ h).ne'
  rw [ellipticScalarB]
  field_simp

theorem ellipticScalarB_normSq (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) :
    Complex.normSq (ellipticScalarB σ κ) =
      (σ - Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2)) / 2 := by
  have ha := ellipticScalarA_pos σ κ h
  have hd := Real.sq_sqrt (ellipticScalar_discriminant_pos σ κ h).le
  have hden : Complex.normSq (2 * (ellipticScalarA σ κ : ℂ)) =
      4 * ellipticScalarA σ κ ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal]
    norm_num
    ring
  rw [ellipticScalarB, Complex.normSq_div, hden, Complex.normSq_eq_norm_sq]
  apply (div_eq_iff (by positivity : 4 * ellipticScalarA σ κ ^ 2 ≠ 0)).mpr
  rw [ellipticScalarA_sq σ κ h]
  nlinarith

theorem ellipticScalar_variance (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) :
    Complex.normSq (ellipticScalarA σ κ : ℂ) +
      Complex.normSq (ellipticScalarB σ κ) = σ := by
  rw [Complex.normSq_ofReal, ← pow_two, ellipticScalarA_sq σ κ h,
    ellipticScalarB_normSq σ κ h]
  ring

theorem ellipticScalar_determinant (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) :
    ellipticScalarA σ κ ^ 2 - Complex.normSq (ellipticScalarB σ κ) =
      Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2) := by
  rw [ellipticScalarA_sq σ κ h, ellipticScalarB_normSq σ κ h]
  ring

theorem ellipticScalar_determinant_pos (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) :
    0 < ellipticScalarA σ κ ^ 2 - Complex.normSq (ellipticScalarB σ κ) := by
  rw [ellipticScalar_determinant σ κ h]
  exact Real.sqrt_pos.mpr (ellipticScalar_discriminant_pos σ κ h)

/-- The real-linear map whose covariance parameters are certified above. -/
def ellipticScalarCLM (σ : ℝ) (κ : ℂ) : ℂ →L[ℝ] ℂ :=
  (ellipticScalarA σ κ : ℂ) • ContinuousLinearMap.id ℝ ℂ +
    ellipticScalarB σ κ • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp] theorem ellipticScalarCLM_apply (σ : ℝ) (κ z : ℂ) :
    ellipticScalarCLM σ κ z =
      (ellipticScalarA σ κ : ℂ) * z + ellipticScalarB σ κ * star z := rfl

/-- A genuine Gaussian construction, with no unproved moment assumptions. -/
def ellipticScalarGaussian (σ : ℝ) (κ : ℂ) : Measure ℂ :=
  standardComplexGaussian.map (ellipticScalarCLM σ κ)

instance ellipticScalarGaussian_probability (σ : ℝ) (κ : ℂ) :
    IsProbabilityMeasure (ellipticScalarGaussian σ κ) := by
  unfold ellipticScalarGaussian
  infer_instance

instance ellipticScalarGaussian_isGaussian (σ : ℝ) (κ : ℂ) :
    IsGaussian (ellipticScalarGaussian σ κ) := by
  have := isGaussian_standardComplexGaussian
  unfold ellipticScalarGaussian
  infer_instance

end HeatFlow
