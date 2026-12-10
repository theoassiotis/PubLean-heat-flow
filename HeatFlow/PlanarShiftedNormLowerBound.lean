module

public import HeatFlow.PolynomialDiskJensen
public import HeatFlow.PlanarShiftedGaussianIntegral
public import HeatFlow.GaussianHermiteOrthogonality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite exact disk Jensen lower bounds for the actual shifted Gaussian polynomial norm. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Real Set Metric
open scoped Topology ENNReal

namespace HeatFlow

/-- The literal shifted scalar Gaussian polynomial norm in the source's size normalization. -/
def planarShiftedPolynomialNormSq (N : Size) (v : ℝ) (c a : ℂ) (p : Polynomial ℂ) : ℝ :=
  ∫ z : ℂ, ‖p.eval z‖ ^ 2 ∂planarShiftedGaussianLaw N v c a

/-- The actual shifted Gaussian polynomial norm is intrinsically integrable. -/
theorem integrable_planarShiftedGaussian_polynomial_norm_sq
    (N : Size) (v : ℝ) (c a : ℂ) (p : Polynomial ℂ) :
    Integrable (fun z : ℂ => ‖p.eval z‖ ^ 2) (planarShiftedGaussianLaw N v c a) := by
  let q := p.comp (X + C a)
  have hi := (integrable_ellipticScalarGaussian_polynomial_mul_star
    (v / (N : ℕ)) (c / (N : ℕ)) q q).norm
  rw [planarShiftedGaussianLaw, integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun z : ℂ => ‖p.eval (a + z)‖ ^ 2)
    (ellipticScalarGaussian (v / (N : ℕ)) (c / (N : ℕ)))
  simpa only [Function.comp_apply, q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    norm_mul, norm_star, ← pow_two, add_comm a] using hi

/-- Finite exact shifted-norm Jensen bound on every disk, with the literal Gaussian density. -/
theorem planarShiftedPolynomialNormSq_ge_disk_jensen
    (N : Size) (v : ℝ) (c a : ℂ) (hc : ‖c‖ < v)
    {p : Polynomial ℂ} (hp : p.Monic) (b : ℂ) (R : ℝ) (hR : 0 < R) :
    ((N : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c‖ ^ 2))) * (Real.pi * R ^ 2) *
      Real.exp ((Real.pi * R ^ 2)⁻¹ * (∫ z in ball b R,
        2 * Real.log ‖p.eval z‖ - (N : ℝ) * ellipticScalarQuadratic v c a z)) ≤
      planarShiftedPolynomialNormSq N v c a p := by
  let K := ((N : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c‖ ^ 2)))
  have hpdf : Measurable (fun z : ℂ => ENNReal.ofReal (planarShiftedGaussianDensity N v c a z)) :=
    (continuous_planarShiftedGaussianDensity N v c a).measurable.ennreal_ofReal
  have hfinite : ∀ᵐ z : ℂ ∂volume.restrict (ball b R),
      ENNReal.ofReal (planarShiftedGaussianDensity N v c a z) < ∞ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have he : (∫ z in ball b R, ‖p.eval z‖ ^ 2 ∂planarShiftedGaussianLaw N v c a) =
      K * ∫ z in ball b R, ‖p.eval z‖ ^ 2 * Real.exp (-((N : ℝ) * ellipticScalarQuadratic v c a z)) := by
    rw [planarShiftedGaussianLaw_eq_withDensity N v c a hc,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hpdf hfinite _ measurableSet_ball,
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_ball
    intro z _
    change (ENNReal.ofReal (planarShiftedGaussianDensity N v c a z)).toReal * ‖p.eval z‖ ^ 2 = _
    rw [ENNReal.toReal_ofReal (planarShiftedGaussianDensity_nonneg N v c a z)]
    unfold planarShiftedGaussianDensity K
    rw [neg_mul]
    ring
  have hrestrict := setIntegral_le_integral (s := ball b R)
    (integrable_planarShiftedGaussian_polynomial_norm_sq N v c a p)
    (ae_of_all _ (fun _ => sq_nonneg _))
  rw [he] at hrestrict
  have hj := disk_jensen_polynomial_exp_weight hp
    (fun z => (N : ℝ) * ellipticScalarQuadratic v c a z)
    (continuous_const.mul (continuous_ellipticScalarQuadratic v c a)) b R hR
  have hK : 0 ≤ K := by unfold K; positivity
  simpa only [K, planarShiftedPolynomialNormSq, mul_assoc] using
    (mul_le_mul_of_nonneg_left hj hK).trans hrestrict

/-- Size-normalized exact disk Jensen lower bound, in terms of the actual log-polynomial potential. -/
theorem planarShiftedPolynomialNormSq_ge_disk_normalized
    (N : Size) (v : ℝ) (c a : ℂ) (hc : ‖c‖ < v)
    {p : Polynomial ℂ} (hp : p.Monic) (b : ℂ) (R : ℝ) (hR : 0 < R) :
    ((N : ℝ) * R ^ 2 / Real.sqrt (v ^ 2 - ‖c‖ ^ 2)) *
      Real.exp ((N : ℝ) *
        (2 * (Real.pi * R ^ 2)⁻¹ * (∫ z in ball b R, polynomialLogPotential N p z) -
          (Real.pi * R ^ 2)⁻¹ * (∫ z in ball b R, ellipticScalarQuadratic v c a z))) ≤
      planarShiftedPolynomialNormSq N v c a p := by
  have hn : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  have hlog (z : ℂ) : Real.log ‖p.eval z‖ = (N : ℝ) * polynomialLogPotential N p z := by
    rw [polynomialLogPotential, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have hpi : IntegrableOn (polynomialLogPotential N p) (ball b R) volume :=
    (integrableOn_polynomialLogPotential_compact N hp (isCompact_closedBall b R)).mono_set ball_subset_closedBall
  have hQi : IntegrableOn (ellipticScalarQuadratic v c a) (ball b R) volume :=
    ((continuous_ellipticScalarQuadratic v c a).continuousOn.integrableOn_compact
      (isCompact_closedBall b R)).mono_set ball_subset_closedBall
  have he : (∫ z in ball b R, 2 * Real.log ‖p.eval z‖ - (N : ℝ) * ellipticScalarQuadratic v c a z) =
      2 * (N : ℝ) * (∫ z in ball b R, polynomialLogPotential N p z) -
        (N : ℝ) * ∫ z in ball b R, ellipticScalarQuadratic v c a z := by
    have hfun : (fun z : ℂ => 2 * Real.log ‖p.eval z‖ - (N : ℝ) * ellipticScalarQuadratic v c a z) =
        (fun z : ℂ => (2 * (N : ℝ)) * polynomialLogPotential N p z -
          (N : ℝ) * ellipticScalarQuadratic v c a z) := by
      funext z; rw [hlog]; ring
    rw [hfun, integral_sub (hpi.const_mul _) (hQi.const_mul _), integral_const_mul, integral_const_mul]
  have hbound := planarShiftedPolynomialNormSq_ge_disk_jensen N v c a hc hp b R hR
  rw [he] at hbound
  have hsqrt : Real.sqrt (v ^ 2 - ‖c‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (ellipticScalar_discriminant_pos v c hc)).ne'
  convert hbound using 1
  · congr 1
    · field_simp
    · congr 1; ring

/-- The shifted Gaussian polynomial norm of a monic polynomial is strictly positive. -/
theorem planarShiftedPolynomialNormSq_pos
    (N : Size) (v : ℝ) (c a : ℂ) (hc : ‖c‖ < v) {p : Polynomial ℂ} (hp : p.Monic) :
    0 < planarShiftedPolynomialNormSq N v c a p := by
  have hb := planarShiftedPolynomialNormSq_ge_disk_normalized N v c a hc hp 0 1 zero_lt_one
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.pos
  have hsqrt := Real.sqrt_pos.mpr (ellipticScalar_discriminant_pos v c hc)
  exact (mul_pos (div_pos (mul_pos hn (by norm_num)) hsqrt) (Real.exp_pos _)).trans_le hb

end HeatFlow
