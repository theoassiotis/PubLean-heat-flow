module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Complex Metric Set MeasureTheory Real

namespace HeatFlow

private theorem analyticOnNhd_log_one_add_mul (c : ℂ) (hc : ‖c‖ < 1) :
    AnalyticOnNhd ℂ (fun w : ℂ => Complex.log (1 + star c * w)) (closedBall 0 1) := by
  have hd : DifferentiableOn ℂ Complex.log slitPlane :=
    fun _ hw => (differentiableAt_log hw).differentiableWithinAt
  have ha := hd.analyticOnNhd isOpen_slitPlane
  intro w hw
  have hnorm : ‖w‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hw
  have hs : 1 + star c * w ∈ slitPlane := by
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg c) hnorm).trans_lt hc
  exact (ha _ hs).comp (f := fun z : ℂ => 1 + star c * z) (by fun_prop)

private theorem circleAverage_eq_analytic_unit {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) : circleAverage f 0 1 = f 0 := by
  have hd : DifferentiableOn ℂ f (closure (ball (0 : ℂ) (1 : ℝ))) := by
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact hf.differentiableOn
  simpa only [abs_one] using
    (show DiffContOnCl ℂ f (ball 0 |(1 : ℝ)|) from by
      rw [abs_one]
      exact hd.diffContOnCl).circleAverage

/-- The constant and second angular Fourier coefficients of the elliptic
logarithmic correction, in the precise combination selected by the translated disk. -/
theorem circleAverage_elliptic_log_phase_mul_radialWeight (c u : ℂ) (hc : ‖c‖ < 1) :
    circleAverage (fun w : ℂ =>
      Real.log ‖1 + star c * w ^ 2‖ * (1 + (u ^ 2 * star (w ^ 2)).re)) 0 1 =
        (u ^ 2 * star c).re / 2 := by
  let f (w : ℂ) := Complex.log (1 + star c * w)
  let A (w : ℂ) := f (w ^ 2)
  let B (w : ℂ) := star (u ^ 2) * w ^ 2 * A w
  let D (w : ℂ) := u ^ 2 * dslope f 0 (w ^ 2)
  let H (w : ℂ) := A w + (B w + D w) / 2
  have hf : AnalyticOnNhd ℂ f (closedBall 0 1) := analyticOnNhd_log_one_add_mul c hc
  have hsquare {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : w ^ 2 ∈ closedBall (0 : ℂ) 1 := by
    simp only [mem_closedBall, dist_zero_right] at hw ⊢
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg w) hw
  have hH : AnalyticOnNhd ℂ H (closedBall 0 1) := by
    intro w hw
    have hs : AnalyticAt ℂ (fun z : ℂ => z ^ 2) w := by fun_prop
    have hA : AnalyticAt ℂ A w := (hf _ (hsquare hw)).comp
      (f := fun z : ℂ => z ^ 2) hs
    have hDa : AnalyticAt ℂ (fun z : ℂ => dslope f 0 (z ^ 2)) w :=
      ((hf.dslope 0) _ (hsquare hw)).comp (f := fun z : ℂ => z ^ 2) hs
    dsimp only [H, B, D]
    fun_prop
  have hfi : f 0 = 0 := by simp [f]
  have hdiff : deriv f 0 = star c := by
    have hl : HasDerivAt (fun w : ℂ => 1 + star c * w) (star c) 0 := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id (0 : ℂ)).const_mul (star c)).const_add 1)
    have h1 : 1 + star c * (0 : ℂ) ∈ slitPlane := by simp
    have h := (hasDerivAt_log h1).comp (0 : ℂ) hl
    simpa only [f, mul_zero, add_zero, inv_one, one_mul, Function.comp_def] using h.deriv
  have hh : H 0 = (u ^ 2 * star c) / 2 := by
    simp [H, B, D, A, hfi, dslope_same, hdiff]
  have hi : CircleIntegrable H 0 1 := hH.continuousOn.mono sphere_subset_closedBall |>.circleIntegrable (by norm_num)
  have he : circleAverage (fun w : ℂ =>
      Real.log ‖1 + star c * w ^ 2‖ * (1 + (u ^ 2 * star (w ^ 2)).re)) 0 1 =
        circleAverage (Complex.reCLM ∘ H) 0 1 := by
    apply circleAverage_congr_sphere
    intro w hw
    have hnorm : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right, abs_one] using hw
    have hsqnorm : ‖w ^ 2‖ = 1 := by rw [norm_pow, hnorm, one_pow]
    have hn : w ^ 2 ≠ 0 := by intro he; rw [he, norm_zero] at hsqnorm; norm_num at hsqnorm
    have hunit : w ^ 2 * star (w ^ 2) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hsqnorm]
      norm_num
    have hinv : (w ^ 2)⁻¹ = star (w ^ 2) := by
      apply mul_left_cancel₀ hn
      rw [mul_inv_cancel₀ hn, hunit]
    have hD : D w = A w * (u ^ 2 * star (w ^ 2)) := by
      simp only [D, A, dslope_of_ne _ hn, slope_def_field, hfi, sub_zero, div_eq_mul_inv, hinv]
      ring
    have hB : B w = A w * star (u ^ 2 * star (w ^ 2)) := by
      simp only [B, star_mul, star_star]
      ring
    simp only [Function.comp_apply, Complex.reCLM_apply]
    have hre : (A w).re = Real.log ‖1 + star c * w ^ 2‖ := Complex.log_re _
    rw [← hre]
    change (A w).re * (1 + (u ^ 2 * star (w ^ 2)).re) =
      (A w + (B w + D w) / 2).re
    rw [hB, hD]
    generalize hr : A w = x
    generalize hy : u ^ 2 * star (w ^ 2) = y
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [he, Complex.reCLM.circleAverage_comp_comm hi, circleAverage_eq_analytic_unit hH, hh]
  simp only [Complex.reCLM_apply, Complex.div_ofNat_re]

end HeatFlow
