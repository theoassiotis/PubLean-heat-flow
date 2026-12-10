module

public import OV.ComplexGaussianDensity
public import OV.RankOneModel
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import OV.FinitePiDensity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Standard complex Gaussian density with planar Lebesgue normalization -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OV.MatrixModel

noncomputable def standardComplexPDFReal (z : ℂ) : ℝ := Real.pi⁻¹ * Real.exp (-‖z‖^2)

theorem standardComplexPDFReal_pos (z : ℂ) : 0 < standardComplexPDFReal z :=
  mul_pos (inv_pos.mpr Real.pi_pos) (Real.exp_pos _)

theorem measurable_standardComplexPDFReal : Measurable standardComplexPDFReal := by
  unfold standardComplexPDFReal
  fun_prop

theorem standardComplexGaussian_density : standardComplexGaussian =
    (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (standardComplexPDFReal z)) := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let e : ℂ ≃ᵐ ℂ := (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hsq.ne')).unit).toMeasurableEquiv
  have he (z : ℂ) : e z = (Real.sqrt 2)⁻¹ • z := rfl
  have hi (z : ℂ) : e.symm z = Real.sqrt 2 • z := by
    apply e.injective
    rw [e.apply_symm_apply, he, smul_smul, inv_mul_cancel₀ hsq.ne', one_smul]
  have hv : (volume : Measure ℂ).map e = (2 : ℝ≥0∞) • volume := by
    change (volume : Measure ℂ).map (fun z => (Real.sqrt 2)⁻¹ • z) = _
    rw [Measure.map_addHaar_smul _ (inv_ne_zero hsq.ne'), Complex.finrank_real_complex]
    have hp : |((Real.sqrt 2)⁻¹)^2| = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
    rw [abs_inv, hp]
    norm_num
  have hf : Measurable complexGaussianPDF := by unfold complexGaussianPDF; fun_prop
  rw [standardComplexGaussian, stdGaussian_complex_density]
  change ((volume : Measure ℂ).withDensity complexGaussianPDF).map e = _
  rw [map_withDensity_equiv _ e hf, hv, withDensity_smul_measure,
    ← withDensity_smul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change (2 : ℝ≥0∞) * complexGaussianPDF (e.symm z) = _
  rw [hi, complexGaussianPDF]
  have ht : ‖Real.sqrt 2 • z‖^2 = 2 * ‖z‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsq, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [ht]
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  rw [htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  unfold standardComplexPDFReal
  have hexp : -(2 * ‖z‖^2) / 2 = -‖z‖^2 := by ring
  rw [hexp]
  field_simp

theorem integrable_standardComplexPDFReal : Integrable standardComplexPDFReal := by
  have he : ∫⁻ z : ℂ, ENNReal.ofReal (standardComplexPDFReal z) = 1 := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℂ))]
    rw [← withDensity_apply _ MeasurableSet.univ, ← standardComplexGaussian_density]
    simp
  exact ⟨measurable_standardComplexPDFReal.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun z => (standardComplexPDFReal_pos z).le))).mpr
      (by rw [he]; exact ENNReal.one_lt_top)⟩

end OV.MatrixModel
