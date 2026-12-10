module

public import HeatFlow.GaussianPolynomialNorm
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Correspondence between the canonical circular Gaussian law and the planar
density in arXiv:2608.05185v2, Eqs. (14) and (18), specialized to `c = 0`.
Mathlib's `Complex.volume_preserving_equiv_real_prod` identifies complex
Lebesgue volume with `dx dy`. The positive-variance density is kept separate
from the variance-zero Dirac law.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OV.MatrixModel
open scoped ENNReal NNReal

namespace HeatFlow

/-- Complex volume has exactly the product real-coordinate normalization `dx dy`. -/
theorem complex_volume_eq_real_product :
    (volume : Measure ℂ) =
      ((volume : Measure ℝ).prod volume).map Complex.measurableEquivRealProd.symm :=
  Complex.volume_preserving_equiv_real_prod.symm.map_eq.symm

private theorem stdGaussian_smul_density (s : ℝ) (hs : 0 < s) :
    (stdGaussian ℂ).map (fun z : ℂ => s • z) =
      volume.withDensity (fun z : ℂ => ENNReal.ofReal
        ((2 * Real.pi * s ^ 2)⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * s ^ 2)))) := by
  let e : ℂ ≃ᵐ ℂ := MeasurableEquiv.smul₀ s hs.ne'
  have hm : Measurable complexGaussianPDF := by unfold complexGaussianPDF; fun_prop
  have hvol : (volume : Measure ℂ).map e = ENNReal.ofReal ((s ^ 2)⁻¹) • volume := by
    change (volume : Measure ℂ).map (fun z => s • z) = _
    rw [Measure.map_addHaar_smul volume hs.ne', Complex.finrank_real_complex,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
  change (stdGaussian ℂ).map e = _
  rw [stdGaussian_complex_density, map_withDensity_equiv _ e hm, hvol,
    withDensity_smul_measure, ← withDensity_smul
      (f := fun z => complexGaussianPDF (e.symm z)) _ (hm.comp e.symm.measurable)]
  congr 1
  funext z
  change ENNReal.ofReal ((s ^ 2)⁻¹) * complexGaussianPDF (s⁻¹ • z) = _
  rw [complexGaussianPDF, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg s))]
  congr 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_pow, inv_pow]
  have hexp : -((s ^ 2)⁻¹ * ‖z‖ ^ 2) / 2 = -‖z‖ ^ 2 / (2 * s ^ 2) := by
    field_simp
  rw [hexp]
  field_simp

/-- Positive circular variance has planar density `(πρ)⁻¹ exp(-|z|²/ρ)`. -/
theorem circularGaussian_density (ρ : ℝ≥0) (hρ : 0 < (ρ : ℝ)) :
    circularGaussian ρ = volume.withDensity (fun z : ℂ => ENNReal.ofReal
      ((Real.pi * (ρ : ℝ))⁻¹ * Real.exp (-‖z‖ ^ 2 / (ρ : ℝ)))) := by
  let s : ℝ := Real.sqrt (ρ : ℝ) * (Real.sqrt 2)⁻¹
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr hρ) (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
  have hsq : 2 * s ^ 2 = (ρ : ℝ) := by
    dsimp [s]
    rw [mul_pow, inv_pow, Real.sq_sqrt hρ.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hlaw : circularGaussian ρ = (stdGaussian ℂ).map (fun z : ℂ => s • z) := by
    rw [circularGaussian, standardComplexGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    exact smul_smul _ _ _
  rw [hlaw, stdGaussian_smul_density s hs]
  congr 1
  funext z
  rw [← hsq]
  congr 2; ring

/-- Translating the canonical circular Gaussian gives the centered planar density. -/
theorem circularGaussian_translate_density (ρ : ℝ≥0) (hρ : 0 < (ρ : ℝ)) (a : ℂ) :
    (circularGaussian ρ).map (fun z : ℂ => a + z) =
      volume.withDensity (fun z : ℂ => ENNReal.ofReal
        ((Real.pi * (ρ : ℝ))⁻¹ * Real.exp (-‖z - a‖ ^ 2 / (ρ : ℝ)))) := by
  let e : ℂ ≃ᵐ ℂ := MeasurableEquiv.addLeft a
  have hm : Measurable (fun z : ℂ => ENNReal.ofReal
      ((Real.pi * (ρ : ℝ))⁻¹ * Real.exp (-‖z‖ ^ 2 / (ρ : ℝ)))) := by fun_prop
  change (circularGaussian ρ).map e = _
  rw [circularGaussian_density ρ hρ, map_withDensity_equiv _ e hm]
  have hvol : (volume : Measure ℂ).map e = volume := by
    change (volume : Measure ℂ).map (fun z => a + z) = volume
    exact Measure.IsAddLeftInvariant.map_add_left_eq_self a
  rw [hvol]
  congr 1
  funext z
  have he : e.symm z = z - a := by simp [e, sub_eq_add_neg, add_comm]
  rw [he]

/-- Centered polynomial evaluation is integrable for the translated canonical law. -/
theorem integrable_circularGaussian_translate_polynomial_mul_star (ρ : ℝ≥0)
    (a : ℂ) (p q : Polynomial ℂ) :
    Integrable (fun z : ℂ => p.eval (z - a) * star (q.eval (z - a)))
      ((circularGaussian ρ).map (fun z : ℂ => a + z)) := by
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  simpa only [Function.comp_def, add_sub_cancel_left] using
    integrable_circularGaussian_polynomial_mul_star ρ p q

/-- Centering cancels translation exactly in polynomial inner products. -/
theorem integral_circularGaussian_translate_polynomial_mul_star (ρ : ℝ≥0)
    (a : ℂ) (p q : Polynomial ℂ) :
    (∫ z : ℂ, p.eval (z - a) * star (q.eval (z - a))
      ∂(circularGaussian ρ).map (fun z : ℂ => a + z)) =
      ∫ z : ℂ, p.eval z * star (q.eval z) ∂circularGaussian ρ := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [add_sub_cancel_left]

theorem isProbabilityMeasure_circularGaussian_density (ρ : ℝ≥0)
    (hρ : 0 < (ρ : ℝ)) (a : ℂ) :
    IsProbabilityMeasure (volume.withDensity (fun z : ℂ => ENNReal.ofReal
      ((Real.pi * (ρ : ℝ))⁻¹ * Real.exp (-‖z - a‖ ^ 2 / (ρ : ℝ))))) := by
  rw [← circularGaussian_translate_density ρ hρ a]
  infer_instance

theorem isGaussian_circularGaussian_density (ρ : ℝ≥0)
    (hρ : 0 < (ρ : ℝ)) (a : ℂ) :
    IsGaussian (volume.withDensity (fun z : ℂ => ENNReal.ofReal
      ((Real.pi * (ρ : ℝ))⁻¹ * Real.exp (-‖z - a‖ ^ 2 / (ρ : ℝ))))) := by
  rw [← circularGaussian_translate_density ρ hρ a]
  infer_instance

theorem integrable_circularGaussian_density_polynomial_mul_star (ρ : ℝ≥0)
    (hρ : 0 < (ρ : ℝ)) (a : ℂ) (p q : Polynomial ℂ) :
    Integrable (fun z : ℂ => p.eval (z - a) * star (q.eval (z - a)))
      (volume.withDensity (fun z : ℂ => ENNReal.ofReal
        ((Real.pi * (ρ : ℝ))⁻¹ * Real.exp (-‖z - a‖ ^ 2 / (ρ : ℝ))))) := by
  rw [← circularGaussian_translate_density ρ hρ a]
  exact integrable_circularGaussian_translate_polynomial_mul_star ρ a p q

/-- The full finite polynomial inner product also holds for the explicit density. -/
theorem integral_circularGaussian_density_polynomial_mul_star (ρ : ℝ≥0)
    (hρ : 0 < (ρ : ℝ)) (a : ℂ) (p q : Polynomial ℂ) :
    (∫ z : ℂ, p.eval (z - a) * star (q.eval (z - a))
      ∂volume.withDensity (fun z : ℂ => ENNReal.ofReal
        ((Real.pi * (ρ : ℝ))⁻¹ * Real.exp (-‖z - a‖ ^ 2 / (ρ : ℝ))))) =
      ∑ n ∈ Finset.range (max p.natDegree q.natDegree + 1),
        p.coeff n * star (q.coeff n) * (n.factorial : ℂ) * (ρ : ℂ) ^ n := by
  rw [← circularGaussian_translate_density ρ hρ a,
    integral_circularGaussian_translate_polynomial_mul_star,
    integral_circularGaussian_polynomial_mul_star]

/-- Circular monomial orthogonality for the explicit centered density. -/
theorem integral_circularGaussian_density_monomial (ρ : ℝ≥0)
    (hρ : 0 < (ρ : ℝ)) (a : ℂ) (k l : ℕ) :
    (∫ z : ℂ, (z - a) ^ k * star ((z - a) ^ l)
      ∂volume.withDensity (fun z : ℂ => ENNReal.ofReal
        ((Real.pi * (ρ : ℝ))⁻¹ * Real.exp (-‖z - a‖ ^ 2 / (ρ : ℝ))))) =
      if k = l then (k.factorial : ℂ) * (ρ : ℂ) ^ k else 0 := by
  rw [← circularGaussian_translate_density ρ hρ a,
    integral_map (by fun_prop) (by fun_prop)]
  simpa only [add_sub_cancel_left] using integral_circularGaussian_monomial ρ k l

/-- The explicit paper density at circular variance `v/N` and mean `a`. -/
theorem circularGaussian_translate_density_variance (N : Size) (v : ℝ≥0)
    (hv : 0 < (v : ℝ)) (a : ℂ) :
    (circularGaussian (v / (N : ℕ))).map (fun z : ℂ => a + z) =
      volume.withDensity (fun z : ℂ => ENNReal.ofReal
        (((N : ℕ) : ℝ) / (Real.pi * (v : ℝ)) *
          Real.exp (-((N : ℕ) : ℝ) * ‖z - a‖ ^ 2 / (v : ℝ)))) := by
  have hN : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
  have hρ : 0 < ((v / (N : ℕ) : ℝ≥0) : ℝ) := by
    change 0 < (v : ℝ) / ((N : ℕ) : ℝ)
    exact div_pos hv hN
  rw [circularGaussian_translate_density _ hρ a]
  congr 1
  funext z
  simp only [NNReal.coe_div, NNReal.coe_natCast]
  congr 1
  have he : -‖z - a‖ ^ 2 / ((v : ℝ) / ((N : ℕ) : ℝ)) =
      -((N : ℕ) : ℝ) * ‖z - a‖ ^ 2 / (v : ℝ) := by
    field_simp
  rw [he]
  field_simp

/-- Eq. (18), `c = 0`, with the paper's explicit density and arbitrary center. -/
theorem integral_circularGaussian_density_heat_zero_monomial_variance (N : Size)
    (v : ℝ≥0) (hv : 0 < (v : ℝ)) (a : ℂ) (k l : ℕ) :
    (∫ z : ℂ, (heat N 0 (Polynomial.X ^ k)).eval (z - a) *
      star ((heat N 0 (Polynomial.X ^ l)).eval (z - a))
      ∂volume.withDensity (fun z : ℂ => ENNReal.ofReal
        (((N : ℕ) : ℝ) / (Real.pi * (v : ℝ)) *
          Real.exp (-((N : ℕ) : ℝ) * ‖z - a‖ ^ 2 / (v : ℝ))))) =
      if k = l then (k.factorial : ℂ) * ((v : ℂ) / (N : ℕ)) ^ k else 0 := by
  rw [← circularGaussian_translate_density_variance N v hv a,
    integral_map (by fun_prop) (by fun_prop)]
  simpa only [add_sub_cancel_left] using
    integral_circularGaussian_heat_zero_monomial_variance N v k l

end HeatFlow
