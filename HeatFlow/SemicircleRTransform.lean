module

public import HeatFlow.ArcsineChebyshev
public import HeatFlow.CompactCauchyMomentSeries
public import Mathlib.Analysis.Complex.MeanValue

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary semicircle Cauchy-transform and R-transform witnesses. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Metric Filter
open scoped Topology ENNReal

namespace HeatFlow

/-- Exact arcsine weighting for the variance-one semicircle density. -/
theorem semicircleMeasure_one_eq_weighted_arcsine :
    semicircleMeasure 1 = (arcsineMeasure 2).withDensity
      (fun x : ℝ => ENNReal.ofReal (2-x^2/2)) := by
  classical
  rw [semicircleMeasure_eq_withDensity 1 zero_lt_one, arcsineMeasure,
    ← withDensity_mul volume (measurable_arcsineDensity 2) (by fun_prop)]
  apply withDensity_congr_ae
  apply ae_of_all
  intro x
  change ENNReal.ofReal (semicircleDensity 1 x) =
    (if x ∈ Ioo (-2:ℝ) 2 then ENNReal.ofReal (arcsineKernel 2 x) else 0) *
      ENNReal.ofReal (2-x^2/2)
  by_cases hx : x ∈ Ioo (-2:ℝ) 2
  · rw [ite_eq_left hx, ← ENNReal.ofReal_mul (arcsineKernel_nonneg 2 x)]
    congr 1
    have hd : 0 < 4-x^2 := by nlinarith [hx.1,hx.2]
    have hs := Real.sq_sqrt hd.le
    have hn : Real.sqrt (4-x^2) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    unfold semicircleDensity arcsineKernel
    norm_num only [one_pow, mul_one, show (2:ℝ)^2 = 4 by norm_num]
    field_simp
    nlinarith
  · have hd : 4-x^2 ≤ 0 := by
      simp only [mem_Ioo, not_and_or, not_lt] at hx
      rcases hx with hx | hx <;> nlinarith
    rw [ite_eq_right hx, zero_mul]
    simp only [semicircleDensity, mul_one, Real.sqrt_eq_zero_of_nonpos hd, zero_div, ENNReal.ofReal_zero]

private theorem one_sub_mul_ne_zero_of_norm_le (w z : ℂ) (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1-w*z ≠ 0 := by
  intro h
  have hn : ‖w‖*‖z‖ = 1 := by
    rw [← norm_mul, show w*z = 1 by linear_combination -h, norm_one]
  nlinarith [norm_nonneg w, norm_nonneg z]

/-- The exact analytic circle resolvent used in the semicircle inverse Cauchy branch. -/
theorem circleAverage_semicircle_complex_weight (w : ℂ) (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    circleAverage (fun ζ : ℂ => (w⁻¹+w-(ζ+ζ⁻¹))⁻¹ * (1-ζ^2)) 0 1 = w := by
  let f : ℂ → ℂ := fun ζ => (1-ζ^2)/(1-w*ζ)
  have hden (ζ : ℂ) (hζ : ζ ∈ closedBall (0:ℂ) 1) : 1-w*ζ ≠ 0 :=
    one_sub_mul_ne_zero_of_norm_le w ζ hw (mem_closedBall_zero_iff.mp hζ)
  have hf : DiffContOnCl ℂ f (ball (0:ℂ) |(1:ℝ)|) := by
    rw [abs_one]
    constructor
    · intro ζ hζ
      have hn : DifferentiableAt ℂ (fun z : ℂ => 1-z^2) ζ := by fun_prop
      have hd : DifferentiableAt ℂ (fun z : ℂ => 1-w*z) ζ := by fun_prop
      exact (hn.div hd (hden ζ (ball_subset_closedBall hζ))).differentiableWithinAt
    · rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
      exact (continuous_const.sub (continuous_id.pow 2)).continuousOn.div
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn hden
  have hh := hf.circleAverage_smul_div (w := w) (by simpa only [abs_one, mem_ball_zero_iff] using hw)
  have hww : 1-w*w ≠ 0 := one_sub_mul_ne_zero_of_norm_le w w hw hw.le
  have hfw : f w = 1 := by simp only [f, pow_two, div_self hww]
  rw [hfw] at hh
  have he : circleAverage (fun ζ : ℂ => (w⁻¹+w-(ζ+ζ⁻¹))⁻¹ * (1-ζ^2)) 0 1 =
      w * circleAverage (fun ζ : ℂ => (ζ/(ζ-w))*f ζ) 0 1 := by
    change _ = w • circleAverage (fun ζ : ℂ => (ζ/(ζ-w))*f ζ) 0 1
    rw [← circleAverage_fun_smul]
    apply circleAverage_congr_sphere
    intro ζ hζ
    have hz : ‖ζ‖ = 1 := by simpa only [abs_one, mem_sphere_zero_iff_norm] using hζ
    have hz0 : ζ ≠ 0 := by intro h; simp only [h, norm_zero] at hz; norm_num at hz
    have hzw : ζ-w ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h] at hz; linarith)
    have hd := one_sub_mul_ne_zero_of_norm_le w ζ hw hz.le
    have hfac : (w⁻¹+w-(ζ+ζ⁻¹))*w*ζ = (1-w*ζ)*(ζ-w) := by field_simp; ring
    have hr : w⁻¹+w-(ζ+ζ⁻¹) ≠ 0 := by
      intro h
      rw [h, zero_mul, zero_mul] at hfac
      exact (mul_ne_zero hd hzw) hfac.symm
    change (w⁻¹+w-(ζ+ζ⁻¹))⁻¹*(1-ζ^2) = w*((ζ/(ζ-w))*((1-ζ^2)/(1-w*ζ)))
    have hinv : (w⁻¹+w-(ζ+ζ⁻¹))⁻¹ = w*ζ/((1-w*ζ)*(ζ-w)) := by
      apply (eq_div_iff (mul_ne_zero hd hzw)).mpr
      rw [← hfac]
      calc
        _ = ((w⁻¹+w-(ζ+ζ⁻¹))⁻¹*(w⁻¹+w-(ζ+ζ⁻¹)))*(w*ζ) := by ring
        _ = w*ζ := by rw [inv_mul_cancel₀ hr, one_mul]
    rw [hinv]
    field_simp [hd, hzw]
  rw [he]
  have hh' : circleAverage (fun ζ : ℂ => (ζ/(ζ-w))*f ζ) 0 1 = 1 := by
    simpa only [sub_zero, smul_eq_mul] using hh
  rw [hh', mul_one]

/-- The exact cosine formula also holds for complex-valued continuous interval tests. -/
theorem integral_arcsine_complex_eq_cos (R : ℝ) (hR : 0 < R) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (-R) R)) :
    (∫ x, f x ∂arcsineMeasure R) =
      (1/Real.pi : ℝ) • ∫ θ in (0:ℝ)..Real.pi, f (R*Real.cos θ) := by
  let : IsProbabilityMeasure (arcsineMeasure R) := arcsineMeasure_probability R hR
  have hsupp : ∀ᵐ x ∂arcsineMeasure R, x ∈ (arcsineMeasure R).support :=
    (arcsineMeasure R).support_mem_ae
  have hmem : ∀ᵐ x ∂arcsineMeasure R, x ∈ Icc (-R) R :=
    hsupp.mono (fun x hx => support_arcsineMeasure_subset R hx)
  have hi : Integrable f (arcsineMeasure R) := by
    have hh := hf.integrableOn_compact (μ := arcsineMeasure R) isCompact_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at hh
  have ht : IntervalIntegrable (fun θ => f (R*Real.cos θ)) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable_of_Icc Real.pi_pos.le
    apply hf.comp (by fun_prop)
    intro θ _
    constructor <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]
  have hre := integral_arcsine_scale R hR (fun x => (f x).re)
  rw [integral_arcsine_one_eq_integral_cos] at hre
  have him := integral_arcsine_scale R hR (fun x => (f x).im)
  rw [integral_arcsine_one_eq_integral_cos] at him
  apply Complex.ext
  · have hh : (∫ x, f x ∂arcsineMeasure R).re = ∫ x, (f x).re ∂arcsineMeasure R :=
      (Complex.reCLM.integral_comp_comm hi).symm
    rw [hh]
    simp only [Complex.smul_re, smul_eq_mul]
    have hhθ : (∫ θ in (0:ℝ)..Real.pi, f (R*Real.cos θ)).re =
        ∫ θ in (0:ℝ)..Real.pi, (f (R*Real.cos θ)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm ht).symm
    rw [hhθ]
    exact hre
  · have hh : (∫ x, f x ∂arcsineMeasure R).im = ∫ x, (f x).im ∂arcsineMeasure R :=
      (Complex.imCLM.integral_comp_comm hi).symm
    rw [hh]
    simp only [Complex.smul_im, smul_eq_mul]
    have hhθ : (∫ θ in (0:ℝ)..Real.pi, f (R*Real.cos θ)).im =
        ∫ θ in (0:ℝ)..Real.pi, (f (R*Real.cos θ)).im :=
      (Complex.imCLM.intervalIntegral_comp_comm ht).symm
    rw [hhθ]
    exact him

/-- Circle averages of real projections are the exact arcsine integrals. -/
theorem circleAverage_real_projection_eq_arcsine (R : ℝ) (hR : 0 < R) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (-R) R)) :
    circleAverage (fun ζ : ℂ => f (R*ζ.re)) 0 1 = ∫ x, f x ∂arcsineMeasure R := by
  have hθ : Continuous (fun θ : ℝ => f (R*Real.cos θ)) := by
    rw [← continuousOn_univ]
    apply hf.comp (by fun_prop)
    intro θ _
    constructor <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]
  have href : (∫ θ in Real.pi..2*Real.pi, f (R*Real.cos θ)) =
      ∫ θ in (0:ℝ)..Real.pi, f (R*Real.cos θ) := by
    have h := intervalIntegral.integral_comp_sub_left (fun θ => f (R*Real.cos θ)) (2*Real.pi)
      (a := 0) (b := Real.pi)
    rw [show 2*Real.pi-Real.pi=Real.pi by ring, sub_zero] at h
    simp only [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, one_mul, zero_mul, add_zero] at h
    exact h.symm
  rw [integral_arcsine_complex_eq_cos R hR f hf, circleAverage_def]
  simp only [circleMap_zero_re, one_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hθ.intervalIntegrable 0 Real.pi)
    (hθ.intervalIntegrable Real.pi (2*Real.pi)), href, ← two_smul ℝ, smul_smul]
  congr 1
  field_simp

/-- Actual semicircle integration is a weighted circle-average of the real projection. -/
theorem integral_semicircle_one_eq_circleAverage (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (-2) 2)) :
    (∫ x, f x ∂semicircleMeasure 1) =
      circleAverage (fun ζ : ℂ => (2-(2*ζ.re)^2/2 : ℝ) • f (2*ζ.re)) 0 1 := by
  rw [semicircleMeasure_one_eq_weighted_arcsine,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hg : ContinuousOn (fun x : ℝ => (2-x^2/2 : ℝ) • f x) (Icc (-2) 2) :=
    (by fun_prop : Continuous (fun x : ℝ => 2-x^2/2)).continuousOn.smul hf
  calc
    _ = ∫ x, (2-x^2/2 : ℝ) • f x ∂arcsineMeasure 2 := by
      apply integral_congr_ae
      have hsupp : ∀ᵐ x ∂arcsineMeasure 2, x ∈ (arcsineMeasure 2).support :=
        (arcsineMeasure 2).support_mem_ae
      filter_upwards [hsupp] with x hx
      have hx' := support_arcsineMeasure_subset 2 hx
      have hn : 0 ≤ 2-x^2/2 := by nlinarith [hx'.1,hx'.2]
      change (ENNReal.ofReal (2-x^2/2)).toReal • f x = (2-x^2/2 : ℝ) • f x
      rw [ENNReal.toReal_ofReal hn]
    _ = _ := (circleAverage_real_projection_eq_arcsine 2 (by norm_num) _ hg).symm

private theorem semicircle_circle_den_ne (w ζ : ℂ) (hw0 : w ≠ 0) (hw : ‖w‖ < 1) (hζ : ‖ζ‖ = 1) :
    w⁻¹+w-(ζ+ζ⁻¹) ≠ 0 := by
  have hz0 : ζ ≠ 0 := by intro h; simp only [h, norm_zero] at hζ; norm_num at hζ
  have hzw : ζ-w ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h] at hζ; linarith)
  have hd := one_sub_mul_ne_zero_of_norm_le w ζ hw hζ.le
  have hfac : (w⁻¹+w-(ζ+ζ⁻¹))*w*ζ = (1-w*ζ)*(ζ-w) := by field_simp; ring
  intro h
  rw [h, zero_mul, zero_mul] at hfac
  exact (mul_ne_zero hd hzw) hfac.symm

/-- Inversion symmetry turns the complex analytic weight into the real semicircle weight. -/
theorem circleAverage_semicircle_real_weight (w : ℂ) (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    circleAverage (fun ζ : ℂ => (2-(2*ζ.re)^2/2 : ℝ) •
      (w⁻¹+w-((2*ζ.re : ℝ):ℂ))⁻¹) 0 1 = w := by
  let F : ℂ → ℂ := fun ζ => (w⁻¹+w-(ζ+ζ⁻¹))⁻¹ * (1-ζ^2)
  have hi : ContinuousOn (fun ζ : ℂ => ζ⁻¹) (sphere (0:ℂ) 1) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro ζ hζ
    change ζ ≠ 0
    have hn : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    intro hz
    simp only [hz,norm_zero] at hn
    norm_num at hn
  have hF : ContinuousOn F (sphere (0:ℂ) 1) := by
    apply ContinuousOn.mul
    · exact (continuousOn_const.sub (continuousOn_id.add hi)).inv₀
        (fun ζ hζ => semicircle_circle_den_ne w ζ hw0 hw (mem_sphere_zero_iff_norm.mp hζ))
    · fun_prop
  have hFi : ContinuousOn (fun ζ => F ζ⁻¹) (sphere (0:ℂ) 1) := by
    apply hF.comp hi
    intro ζ hζ
    change ζ⁻¹ ∈ sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_inv, mem_sphere_zero_iff_norm.mp hζ, inv_one]
  have he : circleAverage (fun ζ : ℂ => (2-(2*ζ.re)^2/2 : ℝ) •
      (w⁻¹+w-((2*ζ.re : ℝ):ℂ))⁻¹) 0 1 =
      (1/2 : ℂ) • circleAverage (fun ζ => F ζ + F ζ⁻¹) 0 1 := by
    rw [← circleAverage_fun_smul]
    apply circleAverage_congr_sphere
    intro ζ hζ
    have hz : ‖ζ‖ = 1 := by simpa only [abs_one, mem_sphere_zero_iff_norm] using hζ
    have hn : ζ.re^2+ζ.im^2 = 1 := by
      have hh : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
      simpa only [Complex.normSq_apply, pow_two] using hh
    have hs : ζ+ζ⁻¹ = ((2*ζ.re : ℝ):ℂ) := by
      rw [Complex.inv_eq_conj hz]
      apply Complex.ext
      · simp; ring
      · simp
    have hweight : ((2-(2*ζ.re)^2/2 : ℝ):ℂ) =
        (1/2 : ℂ)*((1-ζ^2)+(1-(ζ⁻¹)^2)) := by
      rw [Complex.inv_eq_conj hz]
      apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith
    change (2-(2*ζ.re)^2/2 : ℝ) • (w⁻¹+w-((2*ζ.re : ℝ):ℂ))⁻¹ =
      (1/2:ℂ) * ((w⁻¹+w-(ζ+ζ⁻¹))⁻¹*(1-ζ^2) +
        (w⁻¹+w-(ζ⁻¹+(ζ⁻¹)⁻¹))⁻¹*(1-(ζ⁻¹)^2))
    rw [Complex.real_smul, hweight, inv_inv, add_comm ζ⁻¹ ζ, hs]
    ring
  rw [he, circleAverage_fun_add (hF.circleIntegrable zero_le_one) (hFi.circleIntegrable zero_le_one)]
  have hbase : circleAverage F 0 1 = w := circleAverage_semicircle_complex_weight w hw0 hw
  have hinv : circleAverage (fun ζ => F ζ⁻¹) 0 1 = w :=
    (circleAverage_zero_one_congr_inv (f := F)).trans hbase
  rw [hbase, hinv, smul_eq_mul]
  ring

private theorem semicircle_interval_den_ne (w : ℂ) (hw0 : w ≠ 0) (hw : ‖w‖ < 1)
    (x : ℝ) (hx : x ∈ Icc (-2:ℝ) 2) : w⁻¹+w-(x:ℂ) ≠ 0 := by
  let ζ := circleMap 0 1 (Real.arccos (x/2))
  have hz : ‖ζ‖ = 1 := by simp [ζ]
  have hre : 2*ζ.re = x := by
    dsimp only [ζ]
    rw [circleMap_zero_re, one_mul, Real.cos_arccos (by linarith [hx.1] : -1 ≤ x/2) (by linarith [hx.2] : x/2 ≤ 1)]
    ring
  have hs : ζ+ζ⁻¹ = ((2*ζ.re:ℝ):ℂ) := by
    rw [Complex.inv_eq_conj hz]
    apply Complex.ext
    · simp; ring
    · simp
  have hh := semicircle_circle_den_ne w ζ hw0 hw hz
  rwa [hs, hre] at hh

/-- Exact inverse Cauchy branch of the semicircle law on the whole punctured unit disk. -/
theorem cauchyTransform_semicircle_one_joukowsky (w : ℂ) (hw0 : w ≠ 0) (hw : ‖w‖ < 1) :
    cauchyTransform (semicircleMeasure 1) (w⁻¹+w) = w := by
  have hf : ContinuousOn (fun x : ℝ => (w⁻¹+w-(x:ℂ))⁻¹) (Icc (-2:ℝ) 2) :=
    (continuous_const.sub Complex.continuous_ofReal).continuousOn.inv₀
      (fun x hx => semicircle_interval_den_ne w hw0 hw x hx)
  exact (integral_semicircle_one_eq_circleAverage _ hf).trans
    (circleAverage_semicircle_real_weight w hw0 hw)

/-- The variance-one semicircle has its actual analytic R-transform germ `R(w)=w`. -/
theorem hasRTransform_semicircle_one : HasRTransform (semicircleMeasure 1) (fun w => w) := by
  refine ⟨analyticAt_id, 1, zero_lt_one, ?_⟩
  intro w hw0 hw
  have hwne : w ≠ 0 := norm_pos_iff.mp hw0
  refine ⟨?_, cauchyTransform_semicircle_one_joukowsky w hwne hw⟩
  rintro ⟨x,hx,he⟩
  have hx' : x ∈ Icc (-2:ℝ) 2 := by
    simpa only [support_semicircleMeasure 1 zero_lt_one, Real.sqrt_one, mul_one] using hx
  have hh := semicircle_interval_den_ne w hwne hw x hx'
  exact hh (sub_eq_zero.mpr he.symm)

/-- Exact density scaling of the variance-parameter convention. -/
theorem semicircleDensity_scale_sqrt (s : ℝ) (hs : 0 < s) (x : ℝ) :
    Real.sqrt s * semicircleDensity s (Real.sqrt s*x) = semicircleDensity 1 x := by
  have hr := Real.sqrt_pos.mpr hs
  have hsq := Real.sq_sqrt hs.le
  have he : Real.sqrt (4*s-(Real.sqrt s*x)^2) = Real.sqrt s * Real.sqrt (4-x^2) := by
    rw [show 4*s-(Real.sqrt s*x)^2 = s*(4-x^2) by nlinarith,
      Real.sqrt_mul hs.le]
  unfold semicircleDensity
  rw [he]
  norm_num only [mul_one]
  field_simp
  rw [hsq]
  ring

/-- Positive-variance semicircle laws are literal real dilations of the unit law. -/
theorem semicircleMeasure_map_sqrt (s : ℝ) (hs : 0 < s) :
    (semicircleMeasure 1).map (fun x : ℝ => Real.sqrt s*x) = semicircleMeasure s := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hr := Real.sqrt_pos.mpr hs
  have hcomp : Measurable (fun x : ℝ => f (Real.sqrt s*x)) := hf.comp (measurable_const_mul _)
  rw [lintegral_map hf (measurable_const_mul _), semicircleMeasure_eq_withDensity 1 zero_lt_one,
    semicircleMeasure_eq_withDensity s hs,
    lintegral_withDensity_eq_lintegral_mul _ (continuous_semicircleDensity 1).measurable.ennreal_ofReal
      hcomp,
    lintegral_withDensity_eq_lintegral_mul _ (continuous_semicircleDensity s).measurable.ennreal_ofReal hf]
  change (∫⁻ x, ENNReal.ofReal (semicircleDensity 1 x) * f (Real.sqrt s*x)) =
    ∫⁻ x, ENNReal.ofReal (semicircleDensity s x)*f x
  have he (x : ℝ) : ENNReal.ofReal (semicircleDensity 1 x) * f (Real.sqrt s*x) =
      ENNReal.ofReal (Real.sqrt s) *
        (ENNReal.ofReal (semicircleDensity s (Real.sqrt s*x))*f (Real.sqrt s*x)) := by
    rw [← semicircleDensity_scale_sqrt s hs x, ENNReal.ofReal_mul hr.le, mul_assoc]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (semicircleDensity s x)*f x) :=
    (continuous_semicircleDensity s).measurable.ennreal_ofReal.mul hf
  have hmap := lintegral_map (μ := (volume : Measure ℝ)) hm (measurable_const_mul (Real.sqrt s))
  rw [Real.map_volume_mul_left hr.ne', lintegral_smul_measure] at hmap
  rw [← hmap, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hr.le]
  rw [abs_of_pos (inv_pos.mpr hr), mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul]

/-- Cauchy transforms under the exact positive semicircle dilation. -/
theorem cauchyTransform_semicircle_scale (s : ℝ) (hs : 0 < s) (z : ℂ) :
    cauchyTransform (semicircleMeasure s) ((Real.sqrt s : ℂ)*z) =
      (Real.sqrt s : ℂ)⁻¹ * cauchyTransform (semicircleMeasure 1) z := by
  rw [cauchyTransform, ← semicircleMeasure_map_sqrt s hs,
    integral_map (by fun_prop) (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => ((Real.sqrt s : ℂ)*z-(x:ℂ))⁻¹)
        ((semicircleMeasure 1).map (fun x => Real.sqrt s*x)))]
  rw [cauchyTransform, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    change ((Real.sqrt s : ℂ)*z-((Real.sqrt s*x : ℝ):ℂ))⁻¹ =
      (Real.sqrt s : ℂ)⁻¹*(z-(x:ℂ))⁻¹
    rw [Complex.ofReal_mul, ← mul_sub, mul_inv])

/-- The positive-variance semicircle law has the actual R-transform germ `R(w)=s w`. -/
theorem hasRTransform_semicircle (s : ℝ) (hs : 0 < s) :
    HasRTransform (semicircleMeasure s) (fun w => (s:ℂ)*w) := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hrc : (Real.sqrt s : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrs : (Real.sqrt s : ℂ)^2 = (s:ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
  refine ⟨analyticAt_const.mul analyticAt_id, 1/Real.sqrt s, one_div_pos.mpr hr, ?_⟩
  intro w hw0 hw
  have hwne : w ≠ 0 := norm_pos_iff.mp hw0
  let v : ℂ := (Real.sqrt s : ℂ)*w
  have hv0 : v ≠ 0 := mul_ne_zero hrc hwne
  have hv : ‖v‖ < 1 := by
    change ‖(Real.sqrt s : ℂ)*w‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hh := (lt_div_iff₀ hr).mp hw
    nlinarith
  have he : (Real.sqrt s : ℂ)*(v⁻¹+v) = w⁻¹+(s:ℂ)*w := by
    change (Real.sqrt s : ℂ)*(((Real.sqrt s : ℂ)*w)⁻¹+(Real.sqrt s : ℂ)*w) = _
    rw [mul_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ hrc, one_mul]
    rw [← mul_assoc, ← pow_two, hrs]
  refine ⟨?_, ?_⟩
  · rintro ⟨x,hx,hxw⟩
    have hx' : x ∈ Icc (-2*Real.sqrt s) (2*Real.sqrt s) :=
      support_semicircleMeasure_subset s hs hx
    have hxdiv : x/Real.sqrt s ∈ Icc (-2:ℝ) 2 := by
      constructor
      · apply (le_div_iff₀ hr).mpr
        linarith [hx'.1]
      · apply (div_le_iff₀ hr).mpr
        exact hx'.2
    have hden := semicircle_interval_den_ne v hv0 hv (x/Real.sqrt s) hxdiv
    have hxe : v⁻¹+v = ((x/Real.sqrt s:ℝ):ℂ) := by
      apply mul_left_cancel₀ hrc
      rw [he, ← hxw, Complex.ofReal_div]
      field_simp
    exact hden (sub_eq_zero.mpr hxe)
  · rw [← he, cauchyTransform_semicircle_scale s hs,
      cauchyTransform_semicircle_one_joukowsky v hv0 hv]
    change (Real.sqrt s : ℂ)⁻¹*((Real.sqrt s : ℂ)*w) = w
    rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul]

end HeatFlow
