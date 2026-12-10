module

public import HeatFlow.GaussianEllipticDensity
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Exact quadratic-exponential circular Gaussian integral for Mehler's identity.
The proof completes the square against an actual translated elliptic probability density. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OV.MatrixModel
open scoped ENNReal NNReal ComplexConjugate

namespace HeatFlow

/-- The shifted elliptic density used in quadratic Gaussian completion. -/
def mehlerEllipticDensity (σ : ℝ) (κ m w : ℂ) : ℝ :=
  (Real.pi * Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2))⁻¹ *
    Real.exp (-(σ * ‖w - m‖ ^ 2 - (star κ * (w - m) ^ 2).re) /
      (σ ^ 2 - ‖κ‖ ^ 2))

theorem continuous_mehlerEllipticDensity (σ : ℝ) (κ m : ℂ) :
    Continuous (mehlerEllipticDensity σ κ m) := by
  unfold mehlerEllipticDensity
  fun_prop

theorem mehlerEllipticDensity_nonneg (σ : ℝ) (κ m w : ℂ) :
    0 ≤ mehlerEllipticDensity σ κ m w := by
  unfold mehlerEllipticDensity
  positivity

/-- This is a genuine probability density, so its integral is one. -/
theorem lintegral_mehlerEllipticDensity (σ : ℝ) (κ m : ℂ) (hκ : ‖κ‖ < σ) :
    (∫⁻ w : ℂ, ENNReal.ofReal (mehlerEllipticDensity σ κ m w)) = 1 := by
  have hm : (volume.withDensity (fun w : ℂ =>
      ENNReal.ofReal (mehlerEllipticDensity σ κ m w))) Set.univ = 1 := by
    rw [show volume.withDensity (fun w : ℂ =>
        ENNReal.ofReal (mehlerEllipticDensity σ κ m w)) =
        (ellipticScalarGaussian σ κ).map (fun w : ℂ => m + w) from
      (ellipticScalarGaussian_translate_density σ κ hκ m).symm]
    exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hm
  exact hm

theorem integrable_mehlerEllipticDensity (σ : ℝ) (κ m : ℂ) (hκ : ‖κ‖ < σ) :
    Integrable (mehlerEllipticDensity σ κ m) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (continuous_mehlerEllipticDensity σ κ m).aestronglyMeasurable
    (Filter.Eventually.of_forall (mehlerEllipticDensity_nonneg σ κ m))).mp
  rw [lintegral_mehlerEllipticDensity σ κ m hκ]
  exact ENNReal.one_ne_top

theorem integral_mehlerEllipticDensity (σ : ℝ) (κ m : ℂ) (hκ : ‖κ‖ < σ) :
    (∫ w : ℂ, mehlerEllipticDensity σ κ m w) = 1 := by
  have hh := ofReal_integral_eq_lintegral_ofReal (integrable_mehlerEllipticDensity σ κ m hκ)
    (Filter.Eventually.of_forall (mehlerEllipticDensity_nonneg σ κ m))
  rw [lintegral_mehlerEllipticDensity σ κ m hκ] at hh
  exact ENNReal.ofReal_eq_one.mp hh

/-- Polynomial completing-square identity, before any divisions or integrals. -/
theorem mehler_quadratic_completion (σ : ℝ) (η z w : ℂ) :
    ‖w - (σ : ℂ) * (star z + η * z)‖ ^ 2 -
      (star η * (w - (σ : ℂ) * (star z + η * z)) ^ 2).re =
    (‖w‖ ^ 2 - (star η * w ^ 2).re) -
      2 * σ * (1 - ‖η‖ ^ 2) * (z * w).re +
      σ ^ 2 * (1 - ‖η‖ ^ 2) * (‖z‖ ^ 2 + (η * z ^ 2).re) := by
  simp only [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  ring

theorem mehler_tilt_discriminant_pos (η : ℂ) (hη : ‖η‖ < 1) :
    0 < 1 - ‖η‖ ^ 2 := by nlinarith [norm_nonneg η]

/-- Exact density identity underlying the quadratic Gaussian integral. -/
theorem mehler_tilt_density_identity (ρ : ℝ) (hρ : 0 < ρ) (η z w : ℂ) (hη : ‖η‖ < 1) :
    let D := 1 - ‖η‖ ^ 2
    let σ := ρ / D
    let κ := η * (σ : ℂ)
    let m := (σ : ℂ) * (star z + η * z)
    (Real.pi * ρ)⁻¹ * Real.exp (-‖w‖ ^ 2 / ρ) *
        Real.exp (2 * (z * w).re + (star η * w ^ 2).re / ρ) =
      (Real.sqrt D)⁻¹ * Real.exp (σ * (‖z‖ ^ 2 + (η * z ^ 2).re)) *
        mehlerEllipticDensity σ κ m w := by
  intro D σ κ m
  have hD : 0 < D := mehler_tilt_discriminant_pos η hη
  have hσ : 0 < σ := div_pos hρ hD
  have hρeq : σ * D = ρ := div_mul_cancel₀ ρ hD.ne'
  have hk : ‖κ‖ ^ 2 = ‖η‖ ^ 2 * σ ^ 2 := by
    simp [κ, Complex.norm_real, abs_of_pos hσ, mul_pow]
  have hΔ : σ ^ 2 - ‖κ‖ ^ 2 = σ ^ 2 * D := by rw [hk]; dsimp [D]; ring
  have hsqrt : Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2) = σ * Real.sqrt D := by
    rw [hΔ, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq_eq_abs, abs_of_pos hσ]
  have hstar (v : ℂ) : (star κ * v ^ 2).re = σ * (star η * v ^ 2).re := by
    simp [κ, Complex.mul_re, Complex.mul_im]
    ring
  have he : -(σ * ‖w - m‖ ^ 2 - (star κ * (w - m) ^ 2).re) /
      (σ ^ 2 - ‖κ‖ ^ 2) =
      -‖w‖ ^ 2 / ρ + (2 * (z * w).re + (star η * w ^ 2).re / ρ) -
        σ * (‖z‖ ^ 2 + (η * z ^ 2).re) := by
    rw [hstar, hΔ]
    have hcomp := mehler_quadratic_completion σ η z w
    change ‖w - m‖ ^ 2 - (star η * (w - m) ^ 2).re = _ at hcomp
    rw [show σ * ‖w - m‖ ^ 2 - σ * (star η * (w - m) ^ 2).re =
      σ * (‖w - m‖ ^ 2 - (star η * (w - m) ^ 2).re) by ring, hcomp]
    rw [← hρeq]
    dsimp [D]
    field_simp [hσ.ne', show 1 - ‖η‖ ^ 2 ≠ 0 from hD.ne']
    ring
  rw [mehlerEllipticDensity, he, hsqrt]
  let E := -‖w‖ ^ 2 / ρ + (2 * (z * w).re + (star η * w ^ 2).re / ρ)
  let C := σ * (‖z‖ ^ 2 + (η * z ^ 2).re)
  have hexp : Real.exp C * Real.exp (E - C) = Real.exp E := by
    rw [← Real.exp_add]
    congr 1
    ring
  change (Real.pi * ρ)⁻¹ * Real.exp (-‖w‖ ^ 2 / ρ) *
    Real.exp (2 * (z * w).re + (star η * w ^ 2).re / ρ) =
    (Real.sqrt D)⁻¹ * Real.exp C * ((Real.pi * (σ * Real.sqrt D))⁻¹ * Real.exp (E-C))
  calc
    _ = (Real.pi * ρ)⁻¹ * Real.exp E := by rw [mul_assoc, ← Real.exp_add]
    _ = ((Real.sqrt D)⁻¹ * (Real.pi * (σ * Real.sqrt D))⁻¹) * Real.exp E := by
      congr 1
      rw [← mul_inv_rev, mul_assoc, mul_assoc, ← pow_two, Real.sq_sqrt hD.le, hρeq]
    _ = _ := by rw [← hexp]; ring

/-- Exact quadratic tilt of a circular Gaussian, including actual integrability. -/
theorem circularGaussian_quadratic_tilt (ρ : ℝ≥0) (hρ : 0 < (ρ : ℝ))
    (η z : ℂ) (hη : ‖η‖ < 1) :
    Integrable (fun w : ℂ =>
      Real.exp (2 * (z * w).re + (star η * w ^ 2).re / (ρ : ℝ))) (circularGaussian ρ) ∧
    (∫ w : ℂ, Real.exp (2 * (z * w).re + (star η * w ^ 2).re / (ρ : ℝ))
      ∂circularGaussian ρ) =
      (Real.sqrt (1 - ‖η‖ ^ 2))⁻¹ *
        Real.exp ((ρ : ℝ) / (1 - ‖η‖ ^ 2) * (‖z‖ ^ 2 + (η * z ^ 2).re)) := by
  let D := 1 - ‖η‖ ^ 2
  let σ := (ρ : ℝ) / D
  let κ := η * (σ : ℂ)
  let m := (σ : ℂ) * (star z + η * z)
  let F := fun w : ℂ => Real.exp (2 * (z * w).re + (star η * w ^ 2).re / (ρ : ℝ))
  let pdf := fun w : ℂ => (Real.pi * (ρ : ℝ))⁻¹ * Real.exp (-‖w‖ ^ 2 / (ρ : ℝ))
  let A := (Real.sqrt D)⁻¹ * Real.exp (σ * (‖z‖ ^ 2 + (η * z ^ 2).re))
  have hD : 0 < D := mehler_tilt_discriminant_pos η hη
  have hσ : 0 < σ := div_pos hρ hD
  have hκ : ‖κ‖ < σ := by
    dsimp [κ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]
    nlinarith
  have hpdf : Measurable (fun w : ℂ => ENNReal.ofReal (pdf w)) := by
    dsimp [pdf]
    fun_prop
  have hpdfpos (w : ℂ) : 0 ≤ pdf w := by dsimp [pdf]; positivity
  have hfinite : ∀ᵐ w : ℂ, ENNReal.ofReal (pdf w) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have he : (fun w : ℂ => (ENNReal.ofReal (pdf w)).toReal • F w) =
      fun w => A * mehlerEllipticDensity σ κ m w := by
    funext w
    rw [ENNReal.toReal_ofReal (hpdfpos w), smul_eq_mul]
    exact mehler_tilt_density_identity (ρ : ℝ) hρ η z w hη
  have hi : Integrable F (volume.withDensity (fun w : ℂ => ENNReal.ofReal (pdf w))) := by
    rw [integrable_withDensity_iff_integrable_smul' hpdf hfinite, he]
    exact (integrable_mehlerEllipticDensity σ κ m hκ).const_mul A
  have hint : (∫ w : ℂ, F w ∂volume.withDensity (fun w : ℂ => ENNReal.ofReal (pdf w))) = A := by
    rw [integral_withDensity_eq_integral_toReal_smul hpdf hfinite, he,
      integral_const_mul, integral_mehlerEllipticDensity σ κ m hκ, mul_one]
  have hlaw : circularGaussian ρ = volume.withDensity (fun w : ℂ => ENNReal.ofReal (pdf w)) :=
    circularGaussian_density ρ hρ
  constructor
  · rw [hlaw]
    exact hi
  · rw [hlaw]
    exact hint

/-- The exact Gaussian integral on the positive interpolation range in Eq. (26). -/
theorem circularGaussian_mehler_pos (N : Size) (c z : ℂ) (ℓ : ℝ≥0)
    (hℓ : 0 < (ℓ : ℝ)) (hℓone : ℓ ≤ 1) (hc : ‖c‖ < 1) :
    Integrable (fun w : ℂ =>
      ‖Complex.exp (z * w + (-c / (2 * (N : ℕ) : ℂ)) * w ^ 2)‖ ^ 2)
        (circularGaussian ((N : ℝ≥0) * ℓ)) ∧
    (∫ w : ℂ, ‖Complex.exp (z * w + (-c / (2 * (N : ℕ) : ℂ)) * w ^ 2)‖ ^ 2
      ∂circularGaussian ((N : ℝ≥0) * ℓ)) =
      (Real.sqrt (1 - ‖c‖ ^ 2 * (ℓ : ℝ) ^ 2))⁻¹ *
        Real.exp ((N : ℝ) * (ℓ : ℝ) *
          (‖z‖ ^ 2 - (ℓ : ℝ) * (star c * z ^ 2).re) /
            (1 - ‖c‖ ^ 2 * (ℓ : ℝ) ^ 2)) := by
  let ρ : ℝ≥0 := (N : ℝ≥0) * ℓ
  let η : ℂ := -star c * (ℓ : ℂ)
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.pos
  have hρ : 0 < (ρ : ℝ) := mul_pos hN hℓ
  have hle : (ℓ : ℝ) ≤ 1 := by exact_mod_cast hℓone
  have hnorm : ‖η‖ = ‖c‖ * (ℓ : ℝ) := by simp [η, abs_of_nonneg ℓ.coe_nonneg]
  have hη : ‖η‖ < 1 := by
    rw [hnorm]
    exact (mul_le_of_le_one_right (norm_nonneg c) hle).trans_lt hc
  have he : (fun w : ℂ =>
      ‖Complex.exp (z * w + (-c / (2 * (N : ℕ) : ℂ)) * w ^ 2)‖ ^ 2) =
      fun w => Real.exp (2 * (z * w).re + (star η * w ^ 2).re / (ρ : ℝ)) := by
    funext w
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp [η, ρ, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    field_simp
    ring
  have hquad : (η * z ^ 2).re = -(ℓ : ℝ) * (star c * z ^ 2).re := by
    simp [η, Complex.mul_re, Complex.mul_im]
    ring
  obtain ⟨hi, hint⟩ := circularGaussian_quadratic_tilt ρ hρ η z hη
  rw [← he] at hi hint
  refine ⟨hi, ?_⟩
  rw [hint, hnorm, mul_pow, hquad]
  change (Real.sqrt (1 - ‖c‖ ^ 2 * (ℓ : ℝ) ^ 2))⁻¹ *
    Real.exp (((N : ℝ) * (ℓ : ℝ)) / (1 - ‖c‖ ^ 2 * (ℓ : ℝ) ^ 2) *
      (‖z‖ ^ 2 + -(ℓ : ℝ) * (star c * z ^ 2).re)) = _
  congr 1
  congr 1
  ring

/-- Eq. (26)'s exact Gaussian integral, including the zero-variance endpoint. -/
theorem circularGaussian_mehler (N : Size) (c z : ℂ) (ℓ : ℝ≥0)
    (hℓone : ℓ ≤ 1) (hc : ‖c‖ < 1) :
    Integrable (fun w : ℂ =>
      ‖Complex.exp (z * w + (-c / (2 * (N : ℕ) : ℂ)) * w ^ 2)‖ ^ 2)
        (circularGaussian ((N : ℝ≥0) * ℓ)) ∧
    (∫ w : ℂ, ‖Complex.exp (z * w + (-c / (2 * (N : ℕ) : ℂ)) * w ^ 2)‖ ^ 2
      ∂circularGaussian ((N : ℝ≥0) * ℓ)) =
      (Real.sqrt (1 - ‖c‖ ^ 2 * (ℓ : ℝ) ^ 2))⁻¹ *
        Real.exp ((N : ℝ) * (ℓ : ℝ) *
          (‖z‖ ^ 2 - (ℓ : ℝ) * (star c * z ^ 2).re) /
            (1 - ‖c‖ ^ 2 * (ℓ : ℝ) ^ 2)) := by
  by_cases hzero : ℓ = 0
  · subst ℓ
    simp [circularGaussian_zero]
    exact integrable_dirac (by simp)
  · have hpos : 0 < ℓ := pos_iff_ne_zero.mpr hzero
    exact circularGaussian_mehler_pos N c z ℓ (by exact_mod_cast hpos) hℓone hc

/-- Integrability of the full heat-Hermite exponential on the complete interpolation range. -/
theorem integrable_circularGaussian_mehler (N : Size) (c z : ℂ) (ℓ : ℝ≥0)
    (hℓone : ℓ ≤ 1) (hc : ‖c‖ < 1) :
    Integrable (fun w : ℂ =>
      ‖Complex.exp (z * w + (-c / (2 * (N : ℕ) : ℂ)) * w ^ 2)‖ ^ 2)
        (circularGaussian ((N : ℝ≥0) * ℓ)) :=
  (circularGaussian_mehler N c z ℓ hℓone hc).1

/-- Closed formula matching the exact heat-Hermite Gaussian Parseval normalization. -/
theorem integral_circularGaussian_mehler (N : Size) (c z : ℂ) (ℓ : ℝ≥0)
    (hℓone : ℓ ≤ 1) (hc : ‖c‖ < 1) :
    (∫ w : ℂ, ‖Complex.exp (z * w + (-c / (2 * (N : ℕ) : ℂ)) * w ^ 2)‖ ^ 2
      ∂circularGaussian ((N : ℝ≥0) * ℓ)) =
      (Real.sqrt (1 - ‖c‖ ^ 2 * (ℓ : ℝ) ^ 2))⁻¹ *
        Real.exp ((N : ℝ) * (ℓ : ℝ) *
          (‖z‖ ^ 2 - (ℓ : ℝ) * (star c * z ^ 2).re) /
            (1 - ‖c‖ ^ 2 * (ℓ : ℝ) ^ 2)) :=
  (circularGaussian_mehler N c z ℓ hℓone hc).2

end HeatFlow
