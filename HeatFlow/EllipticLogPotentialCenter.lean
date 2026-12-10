module

public import HeatFlow.EllipticLogPotentialContinuity
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The centered radial part of the ellipse-potential calculation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Polynomial Real
namespace HeatFlow

private theorem one_add_phase_square_ne_zero (c z : ℂ) (hc : ‖c‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 + star c * z^2 ≠ 0 := by
  have hnorm : ‖star c * z^2‖ < 1 := by
    rw [norm_mul, norm_star, norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg c)).trans_lt (by simpa using hc)
  intro h
  have he : star c * z^2 = -1 := by
    calc
      _ = (1 + star c * z^2) - 1 := by ring
      _ = -1 := by rw [h]; simp
  rw [he, norm_neg, norm_one] at hnorm
  exact (lt_irrefl _ hnorm)

private theorem norm_ellipse_unit_eq (c z : ℂ) (hz : ‖z‖ = 1) :
    ‖z + c * star z‖ = ‖1 + star c * z^2‖ := by
  have hunit : star z * z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  calc
    _ = ‖star (z + c * star z)‖ := (norm_star _).symm
    _ = ‖star (z + c * star z) * z‖ := by rw [norm_mul, hz, mul_one]
    _ = _ := by
      congr 1
      rw [star_add, star_mul, star_star, add_mul, hunit]
      ring

/-- Jensen's mean-zero angular contribution for a strict elliptic deformation. -/
theorem circleAverage_log_norm_elliptic_phase (c : ℂ) (hc : ‖c‖ < 1) :
    circleAverage (fun z : ℂ => Real.log ‖1 + star c * z^2‖) 0 1 = 0 := by
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => 1 + star c * z^2) (closedBall 0 |(1 : ℝ)|) := by
    intro z _
    fun_prop
  have hn : ∀ z ∈ closedBall 0 |(1 : ℝ)|, 1 + star c * z^2 ≠ 0 := by
    intro z hz
    apply one_add_phase_square_ne_zero c z hc
    simpa only [mem_closedBall, dist_zero_right, abs_one] using hz
  have h := ha.circleAverage_log_norm_of_ne_zero hn
  simpa using h

/-- The ellipse's actual logarithmic radial circle mean at the center. -/
theorem circleAverage_log_norm_ellipseCLM (c : ℂ) (hc : ‖c‖ < 1) (r : ℝ) (hr : 0 < r) :
    circleAverage (fun z : ℂ => Real.log ‖ellipseCLM 1 c z‖) 0 r = Real.log r := by
  rw [circleAverage_eq_circleAverage_zero_one]
  have he : circleAverage (fun z : ℂ => Real.log ‖ellipseCLM 1 c ((r : ℂ)*z+0)‖) 0 1 =
      circleAverage (fun z : ℂ => Real.log r + Real.log ‖1 + star c * z^2‖) 0 1 := by
    apply circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right, abs_one] using hz
    have hscale : ellipseCLM 1 c ((r : ℂ)*z+0) = (r : ℂ) * (z+c*star z) := by
      simp only [ellipseCLM_apply, Real.sqrt_one, Complex.ofReal_one, one_mul, div_one,
        add_zero, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    have hn : 0 < ‖z+c*star z‖ := by
      rw [norm_ellipse_unit_eq c z hz']
      exact norm_pos_iff.mpr (one_add_phase_square_ne_zero c z hc hz'.le)
    change Real.log ‖ellipseCLM 1 c ((r : ℂ)*z+0)‖ = Real.log r + Real.log ‖1 + star c*z^2‖
    rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Real.log_mul hr.ne' hn.ne', norm_ellipse_unit_eq c z hz']
  rw [he]
  have hi : CircleIntegrable (fun z : ℂ => Real.log ‖1 + star c*z^2‖) 0 1 := by
    convert circleIntegrable_log_norm_polynomial (1 + C (star c) * X^2) 0 1 using 1
    funext z
    simp
  rw [circleAverage_fun_add (circleIntegrable_const _ _ _) hi,
    circleAverage_const, circleAverage_log_norm_elliptic_phase c hc, add_zero]

/-- The actual uniform ellipse potential has the universal center value `-1/2`
for variance one. This is the centered part of the interior quadratic formula. -/
theorem ellipticLogPotential_one_center (c : ℂ) (hc : ‖c‖ < 1) :
    ellipticLogPotential 1 c 0 = -1/2 := by
  let f : ℂ → ℝ := fun w => Real.log ‖ellipseCLM 1 c w‖
  have hm : Measurable (fun w : ℂ => Real.log ‖w‖) := Real.measurable_log.comp measurable_norm
  have hf : Measurable f := hm.comp (ellipseCLM 1 c).continuous.measurable
  have hi : Integrable (fun w : ℂ => Real.log ‖w‖) (ellipticMeasure 1 c) := by
    simpa only [zero_sub, norm_neg] using integrable_log_ellipticMeasure 1 c 0
  have hi' : Integrable f uniformClosedDisk := by
    rw [← uniformClosedDisk_map_ellipseCLM 1 c zero_lt_one hc] at hi
    exact (integrable_map_measure hm.aestronglyMeasurable
      (ellipseCLM 1 c).continuous.measurable.aemeasurable).mp hi
  have hd : IntegrableOn f (closedBall (0 : ℂ) 1) volume := by
    change Integrable f (volume.restrict (closedBall (0 : ℂ) 1))
    rw [uniformClosedDisk] at hi'
    exact (integrable_smul_measure
      (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr Real.pi_pos)) ENNReal.ofReal_ne_top).mp hi'
  have he : closedBall (0 : ℂ) 1 =ᵐ[volume] ball 0 1 := by
    apply (ae_eq_of_subset_of_measure_ge ball_subset_closedBall _
      measurableSet_ball.nullMeasurableSet (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne).symm
    rw [Measure.addHaar_closedBall_eq_addHaar_ball]
  calc
    _ = ∫ w, Real.log ‖w‖ ∂ellipticMeasure 1 c := by simp only [ellipticLogPotential, zero_sub, norm_neg]
    _ = ∫ w, f w ∂uniformClosedDisk := by
      rw [← uniformClosedDisk_map_ellipseCLM 1 c zero_lt_one hc,
        integral_map (ellipseCLM 1 c).continuous.measurable.aemeasurable hm.aestronglyMeasurable]
    _ = Real.pi⁻¹ * ∫ w in ball (0 : ℂ) 1, f w := by
      rw [uniformClosedDisk, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), smul_eq_mul,
        Measure.restrict_congr_set he]
    _ = Real.pi⁻¹ * ∫ r in Ioo 0 1, 2 * Real.pi * r * Real.log r := by
      rw [integral_ball_zero_eq_circleAverage hf (hd.mono_set ball_subset_closedBall)]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      change 2 * Real.pi * r * circleAverage (fun w : ℂ => Real.log ‖ellipseCLM 1 c w‖) 0 r = _
      rw [circleAverage_log_norm_ellipseCLM c hc r hr.1]
    _ = -1/2 := by
      have hh : (∫ r in Ioo 0 1, 2 * Real.pi * r * Real.log r) =
          2 * Real.pi * ∫ r in Ioo 0 1, r * Real.log r := by
        rw [← integral_const_mul]
        congr 1
        funext r
        ring
      rw [hh, integral_radial_mul_log 1 zero_lt_one]
      simp only [one_pow, Real.log_one, mul_zero, zero_div, zero_sub]
      field_simp
      ring

end HeatFlow
