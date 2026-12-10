module

public import HeatFlow.EllipticLogPotentialCenter
public import HeatFlow.EllipticTranslatedPolar
public import HeatFlow.EllipticAngularCoefficient
public import HeatFlow.PlanarQuadraticCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Real
open scoped ENNReal

namespace HeatFlow

private theorem uniformClosedDisk_eq_open :
    uniformClosedDisk = ENNReal.ofReal Real.pi⁻¹ • volume.restrict (ball (0 : ℂ) 1) := by
  unfold uniformClosedDisk
  congr 1
  apply Measure.restrict_congr_set
  apply (ae_eq_of_subset_of_measure_ge ball_subset_closedBall _
    measurableSet_ball.nullMeasurableSet (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne).symm
  rw [Measure.addHaar_closedBall_eq_addHaar_ball]

private theorem ellipseCLM_one_apply (c u : ℂ) :
    ellipseCLM 1 c u = u + c * star u := by simp

private theorem norm_ellipseCLM_unit (c w : ℂ) (hw : ‖w‖ = 1) :
    ‖ellipseCLM 1 c w‖ = ‖1 + star c * w ^ 2‖ := by
  have hunit : star w * w = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hw]
    norm_num
  rw [ellipseCLM_one_apply, ← norm_star (w + c * star w),
    ← mul_one ‖star (w + c * star w)‖, ← hw, ← norm_mul]
  congr 1
  rw [star_add, star_mul, star_star, add_mul, hunit]
  ring

private theorem ellipseCLM_one_ne_zero (c w : ℂ) (hc : ‖c‖ < 1) (hw : w ≠ 0) :
    ellipseCLM 1 c w ≠ 0 := by
  let e := (ellipseCLM 1 c).toContinuousLinearEquivOfDetNeZero
    (ellipseCLM_det_pos 1 c zero_lt_one hc).ne'
  intro hz
  apply hw
  apply e.injective
  change ellipseCLM 1 c w = ellipseCLM 1 c 0
  simpa only [map_zero] using hz

set_option maxRecDepth 4000 in
/-- The ellipse coordinate expresses the quadratic in terms of the disk coordinate. -/
theorem ellipticScalarQuadratic_ellipseCLM_one (c u : ℂ) (hc : ‖c‖ < 1) :
    ellipticScalarQuadratic 1 c 0 (ellipseCLM 1 c u) =
      ‖u‖ ^ 2 + (u ^ 2 * star c).re := by
  have h : 1 - ‖c‖ ^ 2 ≠ 0 := by
    have h' := ellipticScalar_discriminant_pos 1 c hc
    simpa using h'.ne'
  simp only [ellipticScalarQuadratic, ellipseCLM_one_apply, sub_zero, one_mul, one_pow,
    ← Complex.normSq_eq_norm_sq] at h ⊢
  simp only [pow_two, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at h ⊢
  apply (div_eq_iff h).mpr
  ring

/-- The disk coordinate calculation for the actual ellipse logarithmic potential. -/
theorem ellipticLogPotential_ellipseCLM_one_openDisk (c u : ℂ) (hc : ‖c‖ < 1)
    (hu : ‖u‖ < 1) :
    ellipticLogPotential 1 c (ellipseCLM 1 c u) =
      planarEllipseQuadraticPotential c (ellipseCLM 1 c u) := by
  let L := ellipseCLM 1 c
  let f (w : ℂ) := Real.log ‖L w‖
  let g (w : ℂ) := Real.log ‖w‖
  let F := f - g
  let reflect (w : ℂ) := u - w
  have hm : Measurable g := Real.measurable_log.comp measurable_norm
  have hLm := L.continuous.measurable
  have hF : Measurable F := (hm.comp hLm).sub hm
  have hf (w : ℂ) : f (reflect w) = Real.log ‖L u - L w‖ := by
    simp only [f, reflect, map_sub]
  have hI₁ : Integrable (f ∘ reflect) uniformClosedDisk := by
    have hi := integrable_log_ellipticMeasure 1 c (L u)
    rw [← uniformClosedDisk_map_ellipseCLM 1 c zero_lt_one hc] at hi
    have hi' := hi.comp_measurable hLm
    simpa only [Function.comp_def, hf] using hi'
  have hI₀ : Integrable (g ∘ reflect) uniformClosedDisk := by
    change Integrable (fun w : ℂ => Real.log ‖u - w‖) uniformClosedDisk
    rw [← ellipticMeasure_one_zero_eq_uniformClosedDisk]
    exact integrable_log_ellipticMeasure 1 0 u
  have hU : ellipticLogPotential 1 c (L u) = ∫ w, f (reflect w) ∂uniformClosedDisk := by
    unfold ellipticLogPotential
    rw [← uniformClosedDisk_map_ellipseCLM 1 c zero_lt_one hc]
    have hw : Measurable (fun w : ℂ => Real.log ‖L u - w‖) :=
      hm.comp (measurable_const.sub measurable_id)
    rw [integral_map hLm.aemeasurable hw.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => (hf w).symm)
  have hdiff : ellipticLogPotential 1 c (L u) - ellipticLogPotential 1 0 u =
      ∫ w, F (reflect w) ∂uniformClosedDisk := by
    rw [hU, ellipticLogPotential, ellipticMeasure_one_zero_eq_uniformClosedDisk]
    exact (integral_sub hI₁ hI₀).symm
  have hr : MeasurePreserving reflect (volume : Measure ℂ) volume := by
    exact (measurePreserving_add_left volume u).comp (Measure.measurePreserving_neg volume)
  have hpre : reflect ⁻¹' ball u 1 = ball (0 : ℂ) 1 := by
    ext w
    simp only [mem_preimage, mem_ball, dist_eq_norm, reflect]
    rw [show u - w - u = -w by ring, norm_neg, sub_zero]
  have hres := hr.restrict_preimage (measurableSet_ball : MeasurableSet (ball u 1))
  rw [hpre] at hres
  have hI : IntegrableOn F (ball u 1) volume := by
    have hi : Integrable (F ∘ reflect) uniformClosedDisk := hI₁.sub hI₀
    rw [uniformClosedDisk_eq_open] at hi
    have hi' := (integrable_smul_measure
      (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr Real.pi_pos)) ENNReal.ofReal_ne_top).mp hi
    change Integrable F (volume.restrict (ball u 1))
    have hm' : Integrable F ((volume.restrict (ball (0 : ℂ) 1)).map reflect) :=
      (integrable_map_measure hF.aestronglyMeasurable hr.measurable.aemeasurable).mpr hi'
    rwa [hres.map_eq] at hm'
  have hhom (r : ℝ) (hrp : 0 < r) (w : ℂ) (hw : ‖w‖ = 1) : F ((r : ℂ) * w) = F w := by
    have hw' : w ≠ 0 := by intro hz; simp [hz] at hw
    have hL : L w ≠ 0 := ellipseCLM_one_ne_zero c w hc hw'
    have hsm : L ((r : ℂ) * w) = (r : ℂ) * L w := by
      change L (r • w) = r • L w
      exact map_smul L r w
    simp only [F, Pi.sub_apply, f, g, hsm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hrp.le]
    rw [Real.log_mul hrp.ne' (norm_ne_zero_iff.mpr hL),
      Real.log_mul hrp.ne' (norm_ne_zero_iff.mpr hw')]
    ring
  have heven (w : ℂ) : F (-w) = F w := by
    simp only [F, Pi.sub_apply, f, g, map_neg, norm_neg]
  have hcont : ContinuousOn F (sphere (0 : ℂ) 1) := by
    apply (L.continuous.norm.continuousOn.log ?_).sub (continuous_norm.continuousOn.log ?_)
    · intro w hw
      have hnorm : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hw
      have h : w ≠ 0 := by intro hz; simp [hz] at hnorm
      exact norm_ne_zero_iff.mpr (ellipseCLM_one_ne_zero c w hc h)
    · intro w hw
      have hnorm : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hw
      apply norm_ne_zero_iff.mpr
      intro hz
      simp [hz] at hnorm
  have hcircle : circleAverage (fun w : ℂ => F w * (1 + (u ^ 2 * star (w ^ 2)).re)) 0 1 =
      (u ^ 2 * star c).re / 2 := by
    rw [← circleAverage_elliptic_log_phase_mul_radialWeight c u hc]
    apply circleAverage_congr_sphere
    intro w hw
    have hw' : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right, abs_one] using hw
    simp only [F, Pi.sub_apply, f, g, L, norm_ellipseCLM_unit c w hw', hw', Real.log_one, sub_zero]
  have hshift : (∫ w in ball (0 : ℂ) 1, F (reflect w)) = ∫ w in ball u 1, F w := by
    rw [← integral_map hr.measurable.aemeasurable hF.aestronglyMeasurable, hres.map_eq]
  have hbody : ellipticLogPotential 1 c (L u) - ellipticLogPotential 1 0 u =
      (u ^ 2 * star c).re / 2 := by
    rw [hdiff, uniformClosedDisk_eq_open, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), smul_eq_mul,
      hshift, integral_translatedDisk_homogeneous_even u hu F hF hI hhom heven hcont,
      hcircle, ← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne', one_mul]
  rw [ellipticLogPotential_one_zero_eq, ite_eq_left hu.le] at hbody
  change ellipticLogPotential 1 c (L u) = _
  rw [planarEllipseQuadraticPotential, ellipticScalarQuadratic_ellipseCLM_one c u hc]
  linarith

/-- Lemma 3.4 in the paper's normalization, with the formula also on the ellipse boundary. -/
theorem ellipticLogPotential_one_eq_quadratic (c z : ℂ) (hc : ‖c‖ < 1) (hz : z ∈ ellipse 1 c) :
    ellipticLogPotential 1 c z = planarEllipseQuadraticPotential c z := by
  let e := ellipseCLM 1 c
  have hU : Continuous (fun u => ellipticLogPotential 1 c (e u)) :=
    (continuous_unit_ellipticLogPotential c hc).comp e.continuous
  have hV : Continuous (fun u => planarEllipseQuadraticPotential c (e u)) :=
    (((continuous_ellipticScalarQuadratic 1 c 0).div_const 2).sub continuous_const).comp e.continuous
  have hopen : EqOn (fun u => ellipticLogPotential 1 c (e u))
      (fun u => planarEllipseQuadraticPotential c (e u)) (ball 0 1) := by
    intro u hu
    exact ellipticLogPotential_ellipseCLM_one_openDisk c u hc (by
      simpa only [mem_ball, dist_zero_right] using hu)
  have hclosed := hopen.closure hU hV
  rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)] at hclosed
  rw [ellipse_eq_image_closedBall] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  exact hclosed hu

end HeatFlow
