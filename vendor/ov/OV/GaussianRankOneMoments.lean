module

public import OV.IndependentSeries
public import OV.HaarDirichlet

/-! # Gaussian normalization and moments for equation (8) -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace OV.MatrixModel

theorem standardComplexGaussian_normSq_gamma :
    standardComplexGaussian.map (fun z : ℂ => ‖z‖ ^ 2) = gammaMeasure 1 1 := by
  rw [standardComplexGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  convert stdGaussian_complex_halfSquared_gamma using 1
  congr 1
  funext z
  change ‖(Real.sqrt 2)⁻¹ • z‖ ^ 2 = ‖z‖ ^ 2 / 2
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem gamma_one_power_density (n : ℕ) (t : ℝ) :
    ENNReal.ofReal (t ^ n) * gammaPDF 1 1 t =
      ENNReal.ofReal (n.factorial : ℝ) * gammaPDF ((n : ℝ) + 1) 1 t := by
  by_cases ht : 0 ≤ t
  · rw [gammaPDF_of_nonneg ht, gammaPDF_of_nonneg ht,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n.factorial : ℝ))]
    simp only [Real.one_rpow, Real.Gamma_one, one_div, sub_self, Real.rpow_zero, mul_one,
      one_mul, Real.Gamma_nat_eq_factorial, add_sub_cancel_right]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ n)]
    congr 1
    rw [Real.rpow_natCast]
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  · rw [gammaPDF_of_neg (lt_of_not_ge ht), gammaPDF_of_neg (lt_of_not_ge ht), mul_zero, mul_zero]

theorem measurable_gammaDensity (a r : ℝ) : Measurable (gammaPDF a r) :=
  ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a r)

theorem lintegral_gamma_one_pow (n : ℕ) :
    ∫⁻ t, ENNReal.ofReal (t ^ n) ∂gammaMeasure 1 1 = ENNReal.ofReal (n.factorial : ℝ) := by
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaDensity 1 1) (by fun_prop)]
  have he : (fun t : ℝ => gammaPDF 1 1 t * ENNReal.ofReal (t ^ n)) =
      fun t => ENNReal.ofReal (n.factorial : ℝ) * gammaPDF ((n : ℝ) + 1) 1 t := by
    funext t
    rw [mul_comm]
    exact gamma_one_power_density n t
  change (∫⁻ t : ℝ, gammaPDF 1 1 t * ENNReal.ofReal (t ^ n)) = _
  rw [he, lintegral_const_mul _ (measurable_gammaDensity _ _),
    lintegral_gammaPDF_eq_one (by positivity : 0 < (n : ℝ) + 1) zero_lt_one, mul_one]

theorem integrable_gamma_one_pow (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (gammaMeasure 1 1) := by
  have hp : 0 ≤ᵐ[gammaMeasure 1 1] (fun t : ℝ => t ^ n) :=
    (Orbital.gammaMeasure_ae_pos 1).mono (fun t ht => pow_nonneg ht.le _)
  refine ⟨by fun_prop, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal hp).mpr
  rw [lintegral_gamma_one_pow]
  finiteness

theorem integral_gamma_one_pow (n : ℕ) : ∫ t : ℝ, t ^ n ∂gammaMeasure 1 1 = (n.factorial : ℝ) := by
  have hp : 0 ≤ᵐ[gammaMeasure 1 1] (fun t : ℝ => t ^ n) :=
    (Orbital.gammaMeasure_ae_pos 1).mono (fun t ht => pow_nonneg ht.le _)
  have he : ENNReal.ofReal (∫ t : ℝ, t ^ n ∂gammaMeasure 1 1) = ENNReal.ofReal (n.factorial : ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_gamma_one_pow n) hp, lintegral_gamma_one_pow]
  have ht := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hp),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (n.factorial : ℝ))] using ht

theorem integrable_standardComplexGaussian_norm_pow (n : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ (2 * n)) standardComplexGaussian := by
  have h := integrable_gamma_one_pow n
  rw [← standardComplexGaussian_normSq_gamma] at h
  simpa only [Function.comp_def, ← pow_mul] using h.comp_measurable (by fun_prop)

theorem integral_standardComplexGaussian_norm_pow (n : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ (2 * n) ∂standardComplexGaussian = (n.factorial : ℝ) := by
  have h := integral_gamma_one_pow n
  rw [← standardComplexGaussian_normSq_gamma,
    integral_map (by fun_prop) (by fun_prop)] at h
  simpa only [← pow_mul] using h

theorem integral_standardComplexGaussian_id :
    ∫ z : ℂ, z ∂standardComplexGaussian = 0 := by
  rw [standardComplexGaussian, integral_map (by fun_prop) (by fun_prop),
    integral_smul, integral_id_stdGaussian, smul_zero]

theorem memLp_standardComplexGaussian_id : MemLp (fun z : ℂ => z) 2 standardComplexGaussian := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
  exact integrable_standardComplexGaussian_norm_pow 1

end OV.MatrixModel
