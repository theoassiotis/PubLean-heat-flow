module

public import HeatFlow.GaussianEllipticCoefficients
public import HeatFlow.GaussianCircularDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Planar density of the canonical nondegenerate scalar elliptic Gaussian.
The Jacobian is computed over the real two-dimensional complex vector space.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OV.MatrixModel
open scoped ENNReal NNReal

namespace HeatFlow

theorem ellipticScalarCLM_det (σ : ℝ) (κ : ℂ) :
    LinearMap.det (ellipticScalarCLM σ κ : ℂ →ₗ[ℝ] ℂ) =
      ellipticScalarA σ κ ^ 2 - Complex.normSq (ellipticScalarB σ κ) := by
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (ellipticScalarCLM σ κ : ℂ →ₗ[ℝ] ℂ) =
      !![ellipticScalarA σ κ + (ellipticScalarB σ κ).re, (ellipticScalarB σ κ).im;
        (ellipticScalarB σ κ).im, ellipticScalarA σ κ - (ellipticScalarB σ κ).re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
        ellipticScalarCLM_apply, Complex.mul_re, Complex.mul_im]; ring
  rw [← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two]
  simp [Matrix.of_apply, Complex.normSq_apply]
  ring

theorem ellipticScalarCLM_det_pos (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) :
    0 < LinearMap.det (ellipticScalarCLM σ κ : ℂ →ₗ[ℝ] ℂ) := by
  rw [ellipticScalarCLM_det]
  exact ellipticScalar_determinant_pos σ κ h

/-- The nondegenerate real-linear change of variables. -/
def ellipticScalarCLE (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) : ℂ ≃L[ℝ] ℂ :=
  (ellipticScalarCLM σ κ).toContinuousLinearEquivOfDetNeZero
    (ellipticScalarCLM_det_pos σ κ h).ne'

@[simp] theorem ellipticScalarCLE_apply (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) (z : ℂ) :
    ellipticScalarCLE σ κ h z = ellipticScalarCLM σ κ z := rfl

private theorem real_linear_inverse_right (a : ℝ) (b z : ℂ)
    (hd : a ^ 2 - Complex.normSq b ≠ 0) :
    (a : ℂ) * (((a : ℂ) * z - b * star z) / ((a ^ 2 - Complex.normSq b : ℝ) : ℂ)) +
      b * star (((a : ℂ) * z - b * star z) / ((a ^ 2 - Complex.normSq b : ℝ) : ℂ)) = z := by
  have ha : star (a : ℂ) = (a : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  have hdc : star ((a ^ 2 - Complex.normSq b : ℝ) : ℂ) =
      ((a ^ 2 - Complex.normSq b : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  have hdn : ((a ^ 2 - Complex.normSq b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
  have hb : b * star b = (Complex.normSq b : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hprod : (a : ℂ) ^ 2 - b * star b = ((a ^ 2 - Complex.normSq b : ℝ) : ℂ) := by
    rw [hb]
    simp only [Complex.ofReal_sub, Complex.ofReal_pow]
  rw [star_div₀, star_sub, star_mul, star_mul, star_star, ha, hdc]
  calc
    _ = (((a : ℂ) ^ 2 - b * star b) * z) / ((a ^ 2 - Complex.normSq b : ℝ) : ℂ) := by
      field_simp
      ring
    _ = z := by rw [hprod]; exact mul_div_cancel_left₀ z hdn

theorem ellipticScalarCLE_symm_apply (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) (z : ℂ) :
    (ellipticScalarCLE σ κ h).symm z =
      ((ellipticScalarA σ κ : ℂ) * z - ellipticScalarB σ κ * star z) /
        ((ellipticScalarA σ κ ^ 2 - Complex.normSq (ellipticScalarB σ κ) : ℝ) : ℂ) := by
  apply (ellipticScalarCLE σ κ h).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ellipticScalarCLE_apply, ellipticScalarCLM_apply]
  exact (real_linear_inverse_right _ _ z (ellipticScalar_determinant_pos σ κ h).ne').symm

private theorem real_linear_inverse_norm_numerator (a : ℝ) (b z : ℂ) :
    Complex.normSq ((a : ℂ) * z - b * star z) =
      (a ^ 2 + Complex.normSq b) * Complex.normSq z -
        (star (2 * (a : ℂ) * b) * z ^ 2).re := by
  simp [pow_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem ellipticScalarCLE_symm_norm_sq (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) (z : ℂ) :
    ‖(ellipticScalarCLE σ κ h).symm z‖ ^ 2 =
      (σ * ‖z‖ ^ 2 - (star κ * z ^ 2).re) / (σ ^ 2 - ‖κ‖ ^ 2) := by
  rw [ellipticScalarCLE_symm_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_div,
    real_linear_inverse_norm_numerator]
  have hv : ellipticScalarA σ κ ^ 2 + Complex.normSq (ellipticScalarB σ κ) = σ := by
    simpa only [Complex.normSq_ofReal, pow_two] using ellipticScalar_variance σ κ h
  have hd : (ellipticScalarA σ κ ^ 2 - Complex.normSq (ellipticScalarB σ κ)) ^ 2 =
      σ ^ 2 - ‖κ‖ ^ 2 := by
    rw [ellipticScalar_determinant σ κ h,
      Real.sq_sqrt (ellipticScalar_discriminant_pos σ κ h).le]
  rw [hv, ellipticScalar_pseudocovariance σ κ h, Complex.normSq_ofReal, ← pow_two, hd,
    Complex.normSq_eq_norm_sq]

theorem ellipticScalarCLM_map_volume (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) :
    (volume : Measure ℂ).map (ellipticScalarCLM σ κ) =
      ENNReal.ofReal ((Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2))⁻¹) • volume := by
  change (volume : Measure ℂ).map (ellipticScalarCLM σ κ : ℂ →ₗ[ℝ] ℂ) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (ellipticScalarCLM_det_pos σ κ h).ne',
    ellipticScalarCLM_det, ellipticScalar_determinant σ κ h,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

/-- The canonical elliptic Gaussian has exactly the planar density of Eq. (14). -/
theorem ellipticScalarGaussian_density (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) :
    ellipticScalarGaussian σ κ =
      volume.withDensity (fun z : ℂ => ENNReal.ofReal
        ((Real.pi * Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2))⁻¹ *
          Real.exp (-(σ * ‖z‖ ^ 2 - (star κ * z ^ 2).re) / (σ ^ 2 - ‖κ‖ ^ 2)))) := by
  let e : ℂ ≃ᵐ ℂ := (ellipticScalarCLE σ κ h).toHomeomorph.toMeasurableEquiv
  have hstd : standardComplexGaussian = volume.withDensity
      (fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))) := by
    simpa using circularGaussian_density (1 : ℝ≥0) (by norm_num)
  have hm : Measurable (fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))) := by
    fun_prop
  have hvol : (volume : Measure ℂ).map e =
      ENNReal.ofReal ((Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2))⁻¹) • volume :=
    ellipticScalarCLM_map_volume σ κ h
  change standardComplexGaussian.map e = _
  rw [hstd, map_withDensity_equiv _ e hm, hvol, withDensity_smul_measure,
    ← withDensity_smul
      (f := fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖e.symm z‖ ^ 2)))
      _ (hm.comp e.symm.measurable)]
  congr 1
  funext z
  change ENNReal.ofReal ((Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2))⁻¹) *
    ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖(ellipticScalarCLE σ κ h).symm z‖ ^ 2)) = _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    ellipticScalarCLE_symm_norm_sq σ κ h]
  congr 1
  simp only [neg_div]
  field_simp

/-- Arbitrary means are obtained by translation of the exact elliptic density. -/
theorem ellipticScalarGaussian_translate_density (σ : ℝ) (κ : ℂ)
    (h : ‖κ‖ < σ) (a : ℂ) :
    (ellipticScalarGaussian σ κ).map (fun z : ℂ => a + z) =
      volume.withDensity (fun z : ℂ => ENNReal.ofReal
        ((Real.pi * Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2))⁻¹ *
          Real.exp (-(σ * ‖z - a‖ ^ 2 - (star κ * (z - a) ^ 2).re) /
            (σ ^ 2 - ‖κ‖ ^ 2)))) := by
  let e : ℂ ≃ᵐ ℂ := MeasurableEquiv.addLeft a
  have hm : Measurable (fun z : ℂ => ENNReal.ofReal
      ((Real.pi * Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2))⁻¹ *
        Real.exp (-(σ * ‖z‖ ^ 2 - (star κ * z ^ 2).re) / (σ ^ 2 - ‖κ‖ ^ 2)))) := by
    fun_prop
  change (ellipticScalarGaussian σ κ).map e = _
  rw [ellipticScalarGaussian_density σ κ h, map_withDensity_equiv _ e hm]
  have hvol : (volume : Measure ℂ).map e = volume := by
    change (volume : Measure ℂ).map (fun z => a + z) = volume
    exact Measure.IsAddLeftInvariant.map_add_left_eq_self a
  rw [hvol]
  congr 1
  funext z
  have he : e.symm z = z - a := by simp [e, sub_eq_add_neg, add_comm]
  rw [he]

/-- Strict admissibility survives the paper's common normalization by `N`. -/
theorem ellipticScalar_admissible_div_size (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ < v) :
    ‖c / (N : ℕ)‖ < v / (N : ℕ) := by
  rw [norm_div, RCLike.norm_natCast]
  exact div_lt_div_of_pos_right h (by exact_mod_cast N.pos)

/-- Eq. (14), with exactly the paper's variance and pseudocovariance divided by `N`. -/
theorem ellipticScalarGaussian_translate_density_variance (N : Size) (v : ℝ)
    (c a : ℂ) (h : ‖c‖ < v) :
    (ellipticScalarGaussian (v / (N : ℕ)) (c / (N : ℕ))).map (fun z : ℂ => a + z) =
      volume.withDensity (fun z : ℂ => ENNReal.ofReal
        (((N : ℕ) : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c‖ ^ 2)) *
          Real.exp (-((N : ℕ) : ℝ) *
            (v * ‖z - a‖ ^ 2 - (star c * (z - a) ^ 2).re) / (v ^ 2 - ‖c‖ ^ 2)))) := by
  let r : ℝ := (N : ℕ)
  have hr : 0 < r := by dsimp [r]; exact_mod_cast N.pos
  have hd := ellipticScalar_discriminant_pos v c h
  have hn : ‖c / (N : ℕ)‖ = ‖c‖ / r := by rw [norm_div, RCLike.norm_natCast]
  have hΔ : (v / (N : ℕ)) ^ 2 - ‖c / (N : ℕ)‖ ^ 2 = (v ^ 2 - ‖c‖ ^ 2) / r ^ 2 := by
    rw [hn]
    change (v / r) ^ 2 - (‖c‖ / r) ^ 2 = _
    rw [div_pow, div_pow, sub_div]
  have hsqrt : Real.sqrt ((v / (N : ℕ)) ^ 2 - ‖c / (N : ℕ)‖ ^ 2) =
      Real.sqrt (v ^ 2 - ‖c‖ ^ 2) / r := by
    rw [hΔ, Real.sqrt_div hd.le, Real.sqrt_sq_eq_abs, abs_of_pos hr]
  have hre (w : ℂ) : (star (c / (N : ℕ)) * w ^ 2).re = (star c * w ^ 2).re / r := by
    rw [star_div₀, star_natCast, div_mul_eq_mul_div]
    change ((star c * w ^ 2) / (r : ℂ)).re = _
    exact Complex.div_ofReal_re _ _
  rw [ellipticScalarGaussian_translate_density _ _ (ellipticScalar_admissible_div_size N v c h) a]
  congr 1
  funext z
  rw [hsqrt, hΔ, hre]
  change ENNReal.ofReal ((Real.pi * (Real.sqrt (v ^ 2 - ‖c‖ ^ 2) / r))⁻¹ *
    Real.exp (-((v / r) * ‖z - a‖ ^ 2 - (star c * (z - a) ^ 2).re / r) /
      ((v ^ 2 - ‖c‖ ^ 2) / r ^ 2))) = _
  congr 1
  have he : -((v / r) * ‖z - a‖ ^ 2 - (star c * (z - a) ^ 2).re / r) /
      ((v ^ 2 - ‖c‖ ^ 2) / r ^ 2) =
      -r * (v * ‖z - a‖ ^ 2 - (star c * (z - a) ^ 2).re) / (v ^ 2 - ‖c‖ ^ 2) := by
    field_simp
  rw [he]
  change (Real.pi * (Real.sqrt (v ^ 2 - ‖c‖ ^ 2) / r))⁻¹ *
    Real.exp (-r * (v * ‖z - a‖ ^ 2 - (star c * (z - a) ^ 2).re) / (v ^ 2 - ‖c‖ ^ 2)) =
    r / (Real.pi * Real.sqrt (v ^ 2 - ‖c‖ ^ 2)) *
      Real.exp (-r * (v * ‖z - a‖ ^ 2 - (star c * (z - a) ^ 2).re) / (v ^ 2 - ‖c‖ ^ 2))
  congr 1
  field_simp

end HeatFlow
