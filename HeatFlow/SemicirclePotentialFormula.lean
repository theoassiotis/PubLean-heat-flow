module

public import HeatFlow.SemicircleDiskProjection
public import HeatFlow.EllipticLogPotentialInterior
public import HeatFlow.LogPotentialCutoff

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual real semicircle potential from collapsing ellipse potentials. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Metric Filter
open scoped Topology ENNReal

namespace HeatFlow

private theorem ellipse_real_norm_lower (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    |z.re| ≤ ‖ellipseCLM 1 (r : ℂ) z‖ := by
  have he : (ellipseCLM 1 (r : ℂ) z).re = (1+r)*z.re := by simp; ring
  have h := Complex.abs_re_le_norm (ellipseCLM 1 (r : ℂ) z)
  rw [he, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1+r)] at h
  nlinarith [abs_nonneg z.re]

private theorem ellipse_real_norm_upper (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (z : ℂ) :
    ‖ellipseCLM 1 (r : ℂ) z‖ ≤ 2*‖z‖ := by
  have h := norm_add_le z ((r : ℂ)*star z)
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hr] at h
  have hh : ‖z + (r : ℂ)*star z‖ ≤ 2*‖z‖ := by nlinarith [norm_nonneg z]
  simpa only [ellipseCLM_apply, Real.sqrt_one, Complex.ofReal_one, one_mul, div_one] using hh

private theorem ae_re_ne_disk (x : ℝ) : ∀ᵐ w ∂uniformClosedDisk, w.re ≠ x := by
  have hdom := semicircleMeasure_le_smul_volume 1 zero_lt_one
  have hn : semicircleMeasure 1 {2*x} = 0 :=
    le_antisymm ((hdom {2*x}).trans_eq (by simp)) (by positivity)
  have hpre : uniformClosedDisk {w : ℂ | 2*w.re = 2*x} = 0 := by
    rw [← uniformClosedDisk_map_double_re, Measure.map_apply (show Measurable (fun w : ℂ => 2*w.re) by fun_prop) (measurableSet_singleton (2*x))] at hn
    exact hn
  rw [ae_iff]
  have he : {w : ℂ | ¬w.re ≠ x} = {w : ℂ | 2*w.re = 2*x} := by
    ext w
    simp only [mem_ofPred_eq, not_not]
    constructor <;> intro h <;> linarith
  rwa [he]

private theorem integrable_log_re_disk (x : ℝ) :
    Integrable (fun w : ℂ => Real.log |x-w.re|) uniformClosedDisk := by
  have h := integrable_realLogKernel_semicircle 1 zero_lt_one ((2*x : ℝ) : ℂ)
  rw [← uniformClosedDisk_map_double_re] at h
  have hc := h.comp_measurable (show Measurable (fun w : ℂ => 2*w.re) by fun_prop)
  have hsub := hc.sub (integrable_const (Real.log 2))
  apply hsub.congr
  filter_upwards [ae_re_ne_disk x] with w hw
  change Real.log ‖((2*x : ℝ) : ℂ) - ((2*w.re : ℝ) : ℂ)‖ - Real.log 2 = Real.log |x-w.re|
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show 2*x-2*w.re = 2*(x-w.re) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_mul (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hw))).ne']
  ring

private def collapsingEllipseParameter (n : ℕ) : ℝ := 1 - (((n+2:ℕ):ℝ))⁻¹

private theorem collapsingEllipseParameter_nonneg (n : ℕ) : 0 ≤ collapsingEllipseParameter n := by
  unfold collapsingEllipseParameter
  have hn : (1:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ n+2)
  exact sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr hn)

private theorem collapsingEllipseParameter_lt_one (n : ℕ) : collapsingEllipseParameter n < 1 := by
  unfold collapsingEllipseParameter
  have hp : (0:ℝ) < (((n+2:ℕ):ℝ))⁻¹ := by positivity
  linarith

private theorem tendsto_collapsingEllipseParameter : Tendsto collapsingEllipseParameter atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (((n+2:ℕ):ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
  change Tendsto (fun n : ℕ => 1 - (((n+2:ℕ):ℝ))⁻¹) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h

private theorem tendsto_collapsingEllipse_log_integral (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ w, Real.log ‖ellipseCLM 1 (collapsingEllipseParameter n : ℂ)
      ((t : ℂ)-w)‖ ∂uniformClosedDisk) atTop
      (𝓝 (logPotential (semicircleMeasure 1) ((2*t : ℝ) : ℂ))) := by
  let B : ℝ := 2*(|t|+1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hmem : ∀ᵐ w ∂uniformClosedDisk, ‖w‖ ≤ 1 := by
    rw [uniformClosedDisk]
    exact Measure.ae_smul_measure ((ae_restrict_mem measurableSet_closedBall).mono
      (fun w hw => mem_closedBall_zero_iff.mp hw)) _
  have hlim : (∫ w, Real.log ‖((2*t : ℝ) : ℂ)-((2*w.re : ℝ) : ℂ)‖ ∂uniformClosedDisk) =
      logPotential (semicircleMeasure 1) ((2*t : ℝ) : ℂ) := by
    rw [logPotential, ← uniformClosedDisk_map_double_re]
    rw [integral_map (by fun_prop) (realLogKernel_measurable _).aestronglyMeasurable]
    rfl
  rw [← hlim]
  apply tendsto_integral_of_dominated_convergence (fun w : ℂ =>
      |Real.log (|t-w.re|)| + |Real.log B|)
  · intro n
    exact (Real.measurable_log.comp (show Measurable (fun w : ℂ =>
      ‖ellipseCLM 1 (collapsingEllipseParameter n : ℂ) ((t : ℂ)-w)‖) by fun_prop)).aestronglyMeasurable
  · exact (integrable_log_re_disk t).abs.add (integrable_const _)
  · intro n
    filter_upwards [hmem, ae_re_ne_disk t] with w hw hwt
    let r := collapsingEllipseParameter n
    have hr : 0 ≤ r := collapsingEllipseParameter_nonneg n
    have hr1 : r ≤ 1 := (collapsingEllipseParameter_lt_one n).le
    have hlow : |t-w.re| ≤ ‖ellipseCLM 1 (r : ℂ) ((t : ℂ)-w)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using ellipse_real_norm_lower r hr ((t : ℂ)-w)
    have hupp : ‖ellipseCLM 1 (r : ℂ) ((t : ℂ)-w)‖ ≤ B := by
      have hh := (ellipse_real_norm_upper r hr hr1 ((t : ℂ)-w)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le (t : ℂ) w) (by norm_num : (0:ℝ) ≤ 2))
      rw [Complex.norm_real, Real.norm_eq_abs] at hh
      change ‖ellipseCLM 1 (r : ℂ) ((t : ℂ)-w)‖ ≤ 2*(|t|+1)
      linarith
    have hp : 0 < |t-w.re| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hwt))
    have hl := Real.log_le_log hp hlow
    have hu := Real.log_le_log (hp.trans_le hlow) hupp
    change |Real.log ‖ellipseCLM 1 (r : ℂ) ((t : ℂ)-w)‖| ≤ _
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (Real.log B), neg_abs_le (Real.log |t-w.re|),
      abs_nonneg (Real.log B), abs_nonneg (Real.log |t-w.re|)]
  · filter_upwards [ae_re_ne_disk t] with w hw
    have he : ellipseCLM 1 (1 : ℂ) ((t : ℂ)-w) =
        ((2*t : ℝ) : ℂ)-((2*w.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    have hn : ‖ellipseCLM 1 (1 : ℂ) ((t : ℂ)-w)‖ ≠ 0 := by
      rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      apply abs_ne_zero.mpr
      intro hh
      apply hw
      linarith
    have hc : Tendsto (fun n => (collapsingEllipseParameter n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      change Tendsto (Complex.ofReal ∘ collapsingEllipseParameter) atTop (𝓝 ((1:ℝ):ℂ))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_collapsingEllipseParameter
    have hl : Tendsto (fun n => ellipseCLM 1 (collapsingEllipseParameter n : ℂ) ((t : ℂ)-w))
        atTop (𝓝 (ellipseCLM 1 (1 : ℂ) ((t : ℂ)-w))) := by
      simpa only [ellipseCLM_apply, Real.sqrt_one, Complex.ofReal_one, one_mul, div_one] using
        (tendsto_const_nhds (x := ((t : ℂ)-w))).add (hc.mul_const (star ((t : ℂ)-w)))
    rw [← he]
    exact (Real.continuousAt_log hn).tendsto.comp hl.norm

/-- The variance-one semicircle potential on the open real support interval. -/
theorem logPotential_semicircle_one_real_eq_of_abs_lt (x : ℝ) (hx : |x| < 2) :
    logPotential (semicircleMeasure 1) (x : ℂ) = x^2/4 - 1/2 := by
  have hcalc (t : ℝ) (ht : |t| < 1) :
      logPotential (semicircleMeasure 1) ((2*t : ℝ) : ℂ) = t^2 - 1/2 := by
    have he (n : ℕ) : (∫ w, Real.log ‖ellipseCLM 1 (collapsingEllipseParameter n : ℂ)
        ((t : ℂ)-w)‖ ∂uniformClosedDisk) =
        (1+collapsingEllipseParameter n)*t^2/2 - 1/2 := by
      let r := collapsingEllipseParameter n
      have hr : 0 ≤ r := collapsingEllipseParameter_nonneg n
      have hr1 : ‖(r:ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr]
        exact collapsingEllipseParameter_lt_one n
      have ht' : ‖(t:ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using ht
      calc
        _ = ellipticLogPotential 1 (r:ℂ) (ellipseCLM 1 (r:ℂ) (t:ℂ)) := by
          rw [ellipticLogPotential, ← uniformClosedDisk_map_ellipseCLM 1 (r:ℂ) zero_lt_one hr1]
          have hm : Measurable (fun w : ℂ => Real.log ‖ellipseCLM 1 (r:ℂ) (t:ℂ)-w‖) :=
            Real.measurable_log.comp (measurable_const.sub measurable_id).norm
          rw [integral_map (ellipseCLM 1 (r:ℂ)).continuous.measurable.aemeasurable hm.aestronglyMeasurable]
          apply integral_congr_ae
          exact ae_of_all _ (fun w => by
            change Real.log ‖ellipseCLM 1 (r:ℂ) ((t:ℂ)-w)‖ =
              Real.log ‖ellipseCLM 1 (r:ℂ) (t:ℂ)-ellipseCLM 1 (r:ℂ) w‖
            rw [map_sub])
        _ = planarEllipseQuadraticPotential (r:ℂ) (ellipseCLM 1 (r:ℂ) (t:ℂ)) :=
          ellipticLogPotential_ellipseCLM_one_openDisk (r:ℂ) (t:ℂ) hr1 ht'
        _ = _ := by
          rw [planarEllipseQuadraticPotential, ellipticScalarQuadratic_ellipseCLM_one _ _ hr1]
          simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.star_def,
            Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
    have hh : Tendsto (fun n : ℕ => (∫ w, Real.log ‖ellipseCLM 1 (collapsingEllipseParameter n : ℂ)
        ((t : ℂ)-w)‖ ∂uniformClosedDisk)) atTop (𝓝 (t^2-1/2)) := by
      simp_rw [he]
      have h := (((tendsto_const_nhds (x := (1:ℝ))).add tendsto_collapsingEllipseParameter).mul_const
        (t^2)).div_const 2 |>.sub_const (1/2)
      have hv : (1+1)*t^2/2-1/2 = t^2-1/2 := by ring
      rwa [hv] at h
    exact tendsto_nhds_unique (tendsto_collapsingEllipse_log_integral t) hh
  have ht : |x/2| < 1 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hh := hcalc (x/2) ht
  rw [show 2*(x/2) = x by ring] at hh
  convert hh using 1; ring

/-- The actual quadratic semicircle formula extends continuously to both support endpoints. -/
theorem logPotential_semicircle_one_real_eq (x : ℝ) (hx : |x| ≤ 2) :
    logPotential (semicircleMeasure 1) (x : ℂ) = x^2/4 - 1/2 := by
  have hcont : Continuous (fun y : ℝ => logPotential (semicircleMeasure 1) (y : ℂ)) :=
    (continuous_logPotential_semicircle 1 zero_lt_one).comp Complex.continuous_ofReal
  have hclosed : IsClosed {y : ℝ | logPotential (semicircleMeasure 1) (y : ℂ) = y^2/4 - 1/2} :=
    isClosed_eq hcont (by fun_prop)
  have hi : Ioo (-2:ℝ) 2 ⊆ {y : ℝ | logPotential (semicircleMeasure 1) (y : ℂ) = y^2/4 - 1/2} := by
    intro y hy
    exact logPotential_semicircle_one_real_eq_of_abs_lt y (abs_lt.mpr hy)
  have hh := closure_minimal hi hclosed
  rw [closure_Ioo (by norm_num : (-2:ℝ) ≠ 2)] at hh
  exact hh (abs_le.mp hx)

end HeatFlow
