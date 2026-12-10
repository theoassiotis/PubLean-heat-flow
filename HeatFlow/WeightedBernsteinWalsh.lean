module

public import HeatFlow.LogPotential
public import HeatFlow.PolynomialCircleMean
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Topology.Algebra.InfiniteSum.Field

/-! Analytic components of weighted Bernstein--Walsh for actual compactly supported
real probability potentials. The global exterior maximum theorem is separate. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Bornology Polynomial
open scoped Topology Asymptotics

namespace HeatFlow

/-- A uniform residual-log bound outside twice a compact support radius. -/
theorem weighted_log_residual_bound (R : ℝ) (hR : 0 < R) (z : ℂ)
    (hz : 2 * R ≤ ‖z‖) (x : ℝ) (hx : ‖x‖ ≤ R) :
    ‖Real.log ‖1 - (x : ℂ) / z‖‖ ≤ |Real.log (1/2 : ℝ)| + |Real.log (3/2 : ℝ)| := by
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have hdiv : ‖(x : ℂ) / z‖ ≤ (1/2 : ℝ) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    apply (div_le_iff₀ hzn).mpr
    have hxn : |x| ≤ R := by simpa only [Real.norm_eq_abs] using hx
    linarith
  have hlo : (1/2 : ℝ) ≤ ‖1 - (x : ℂ) / z‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) ((x : ℂ) / z)
    simp only [norm_one] at hh
    linarith
  have hhi : ‖1 - (x : ℂ) / z‖ ≤ (3/2 : ℝ) := by
    have hh := norm_sub_le (1 : ℂ) ((x : ℂ) / z)
    simp only [norm_one] at hh
    linarith
  have hloglo := Real.log_le_log (by norm_num : (0 : ℝ) < 1/2) hlo
  have hloghi := Real.log_le_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hlo) hhi
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log (1/2 : ℝ)), abs_nonneg (Real.log (3/2 : ℝ))]
  · linarith [le_abs_self (Real.log (3/2 : ℝ)), abs_nonneg (Real.log (1/2 : ℝ))]

/-- The compact-support residual logarithmic integral tends to zero at infinity. -/
theorem tendsto_integral_weighted_log_residual (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) :
    Tendsto (fun z : ℂ => ∫ x, Real.log ‖1 - (x : ℂ) / z‖ ∂μ)
      (cobounded ℂ) (𝓝 0) := by
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  have hlarge : ∀ᶠ z : ℂ in cobounded ℂ, 2 * R ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2 * R))
  have : (cobounded ℂ).IsCountablyGenerated := by
    rw [← comap_norm_atTop]
    infer_instance
  have hlim : ∀ᵐ x : ℝ ∂μ, Tendsto (fun z : ℂ => Real.log ‖1 - (x : ℂ) / z‖)
      (cobounded ℂ) (𝓝 0) := by
    apply Filter.Eventually.of_forall
    intro x
    have hi : Tendsto (fun z : ℂ => (x : ℂ) / z) (cobounded ℂ) (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv₀_cobounded (α := ℂ)).const_mul (x : ℂ)
    have hsub : Tendsto (fun z : ℂ => 1 - (x : ℂ) / z) (cobounded ℂ) (𝓝 (1 : ℂ)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ)) (cobounded ℂ) (𝓝 1)).sub hi
    have he := hsub.norm.log (by norm_num : ‖(1 : ℂ)‖ ≠ 0)
    simpa only [norm_one, Real.log_one] using he
  have hh := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := fun z : ℂ => fun x : ℝ => Real.log ‖1 - (x : ℂ) / z‖)
    (f := fun _ => (0 : ℝ))
    (fun _ => |Real.log (1/2 : ℝ)| + |Real.log (3/2 : ℝ)|)
    (Filter.Eventually.of_forall (fun z =>
      (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable))
    (hlarge.mono fun z hz => hsupp.mono fun x hx => weighted_log_residual_bound R hR z hz x (hbound x hx))
    (integrable_const _) hlim
  simpa only [integral_zero] using hh

/-- Exact logarithmic normalization away from the scalar pole and the origin. -/
theorem realLogKernel_sub_log_norm_eq (z : ℂ) (x : ℝ) (hz : z ≠ 0) (hx : z ≠ (x : ℂ)) :
    realLogKernel z x - Real.log ‖z‖ = Real.log ‖1 - (x : ℂ) / z‖ := by
  have he : 1 - (x : ℂ) / z = (z - (x : ℂ)) / z := by field_simp
  rw [he, norm_div, Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
    (norm_ne_zero_iff.mpr hz)]
  rfl

/-- A compactly supported probability has logarithmic mass-one normalization at infinity. -/
theorem tendsto_logPotential_sub_log_norm (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support) :
    Tendsto (fun z : ℂ => logPotential μ z - Real.log ‖z‖) (cobounded ℂ) (𝓝 0) := by
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  have hlarge : ∀ᶠ z : ℂ in cobounded ℂ, 2 * R ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2 * R))
  apply (tendsto_integral_weighted_log_residual μ hK).congr'
  filter_upwards [hlarge] with z hz
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hxn (x : ℝ) (hx : x ∈ μ.support) : z ≠ (x : ℂ) := by
    intro he
    have hb := hbound x hx
    rw [he, Complex.norm_real, Real.norm_eq_abs] at hz
    rw [Real.norm_eq_abs] at hb
    linarith
  have hF : Integrable (fun x : ℝ => Real.log ‖1 - (x : ℂ) / z‖) μ := by
    apply (integrable_const (|Real.log (1/2 : ℝ)| + |Real.log (3/2 : ℝ)|)).mono'
      (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
    exact hsupp.mono fun x hx => weighted_log_residual_bound R hR z hz x (hbound x hx)
  have hG : Integrable (realLogKernel z) μ := by
    apply (hF.add (integrable_const (Real.log ‖z‖))).congr
    filter_upwards [hsupp] with x hx
    have he := realLogKernel_sub_log_norm_eq z x hz0 (hxn x hx)
    change Real.log ‖1 - (x : ℂ) / z‖ + Real.log ‖z‖ = realLogKernel z x
    linarith
  have he : logPotential μ z - Real.log ‖z‖ =
      ∫ x : ℝ, Real.log ‖1 - (x : ℂ) / z‖ ∂μ := by
    calc
      _ = ∫ x : ℝ, realLogKernel z x - Real.log ‖z‖ ∂μ := by
        rw [integral_sub hG (integrable_const _)]
        simp [logPotential]
      _ = _ := integral_congr_ae (hsupp.mono fun x hx =>
        realLogKernel_sub_log_norm_eq z x hz0 (hxn x hx))
  exact he.symm

/-- A monic degree-N polynomial has unit leading ratio in every direction at infinity. -/
theorem tendsto_monic_eval_div_pow (N : ℕ) {p : Polynomial ℂ} (hp : p.Monic)
    (hdegree : p.natDegree = N) :
    Tendsto (fun z : ℂ => p.eval z / z ^ N) (cobounded ℂ) (𝓝 1) := by
  have he : p.eval ~[cobounded ℂ] (fun z => z ^ N) := by
    simpa only [hp.leadingCoeff, one_mul, hdegree] using
      (Polynomial.isEquivalent_cobounded_leading_monomial (P := p))
  have hz : ∀ᶠ z : ℂ in cobounded ℂ, z ^ N ≠ 0 := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
    exact pow_ne_zero _ (norm_pos_iff.mp hz)
  exact (Asymptotics.isEquivalent_iff_tendsto_one hz).mp he

/-- The actual weighted polynomial modulus. -/
def weightedPolynomialModulus (μ : Measure ℝ) (N : ℕ) (p : Polynomial ℂ) (z : ℂ) : ℝ :=
  ‖p.eval z‖ * Real.exp (-(N : ℝ) * logPotential μ z)

theorem continuous_weightedPolynomialModulus (μ : Measure ℝ) (hU : Continuous (logPotential μ))
    (N : ℕ) (p : Polynomial ℂ) : Continuous (weightedPolynomialModulus μ N p) := by
  unfold weightedPolynomialModulus
  exact p.continuous.norm.mul (Real.continuous_exp.comp (continuous_const.mul hU))

/-- The monic weighted modulus tends to one at infinity for the actual compact probability potential. -/
theorem tendsto_weightedPolynomialModulus_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support) (N : ℕ) {p : Polynomial ℂ} (hp : p.Monic)
    (hdegree : p.natDegree = N) :
    Tendsto (weightedPolynomialModulus μ N p) (cobounded ℂ) (𝓝 1) := by
  have hr := (tendsto_monic_eval_div_pow N hp hdegree).norm
  have he := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_logPotential_sub_log_norm μ hK).const_mul (-(N : ℝ)))
  have hlim := hr.mul he
  simp only [norm_one, mul_zero, Real.exp_zero, mul_one] at hlim
  apply hlim.congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
  have hzn : ‖z‖ ≠ 0 := hz.ne'
  have hexp : Real.exp (-(N : ℝ) * (logPotential μ z - Real.log ‖z‖)) =
      Real.exp (-(N : ℝ) * logPotential μ z) * ‖z‖ ^ N := by
    rw [show -(N : ℝ) * (logPotential μ z - Real.log ‖z‖) =
      -(N : ℝ) * logPotential μ z + (N : ℝ) * Real.log ‖z‖ by ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_log hz]
  dsimp only [Function.comp_def]
  rw [norm_div, norm_pow, hexp, weightedPolynomialModulus]
  field_simp

/-- Actual circle/pole product integrability when the closed disk avoids the compact pole support. -/
theorem integrable_circle_realLogKernel_prod (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hsep : ∀ x ∈ μ.support, R < ‖c - (x : ℂ)‖) :
    Integrable (fun q : ℝ × ℝ => Real.log ‖circleMap c R q.2 - (q.1 : ℂ)‖)
      (μ.prod (volume.restrict (Icc 0 (2 * Real.pi)))) := by
  have hcont : ContinuousOn
      (fun q : ℝ × ℝ => Real.log ‖circleMap c R q.2 - (q.1 : ℂ)‖)
      (μ.support ×ˢ Icc 0 (2 * Real.pi)) := by
    apply ContinuousOn.log (by fun_prop)
    intro q hq
    apply norm_ne_zero_iff.mpr
    intro hz
    have he := sub_eq_zero.mp hz
    have hh := circleMap_mem_sphere c hR.le q.2
    rw [he, Metric.mem_sphere, dist_eq_norm, norm_sub_rev] at hh
    exact (ne_of_gt (hsep q.1 hq.1)) hh
  have hi := hcont.integrableOn_compact (μ := μ.prod volume) (hK.prod isCompact_Icc)
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem hsupp] at hi
  exact hi

theorem circleIntegrable_logPotential_of_avoids_support (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hsep : ∀ x ∈ μ.support, R < ‖c - (x : ℂ)‖) :
    CircleIntegrable (logPotential μ) c R := by
  rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
  exact (integrable_circle_realLogKernel_prod μ hK c R hR hsep).integral_prod_right

/-- Exact local circle mean of the actual logarithmic potential off its support. -/
theorem circleAverage_logPotential_of_avoids_support (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hsep : ∀ x ∈ μ.support, R < ‖c - (x : ℂ)‖) :
    Real.circleAverage (logPotential μ) c R = logPotential μ c := by
  have hi := integrable_circle_realLogKernel_prod μ hK c R hR hsep
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  have hmean (x : ℝ) (hx : x ∈ μ.support) :
      Real.circleAverage (fun z : ℂ => Real.log ‖z - (x : ℂ)‖) c R = Real.log ‖c - (x : ℂ)‖ := by
    have ha : AnalyticOnNhd ℂ (fun w : ℂ => w - (x : ℂ)) (Metric.closedBall c |R|) :=
      analyticOnNhd_id.sub analyticOnNhd_const
    apply ha.circleAverage_log_norm_of_ne_zero
    intro w hw hz
    rw [Metric.mem_closedBall, abs_of_pos hR, dist_eq_norm] at hw
    rw [sub_eq_zero.mp hz, norm_sub_rev] at hw
    exact (not_lt_of_ge hw) (hsep x hx)
  unfold Real.circleAverage logPotential realLogKernel
  rw [intervalIntegral.integral_of_le (by positivity), restrict_Ioc_eq_restrict_Icc]
  have hiswap : Integrable (fun q : ℝ × ℝ => Real.log ‖circleMap c R q.1 - (q.2 : ℂ)‖)
      ((volume.restrict (Icc 0 (2 * Real.pi))).prod μ) := hi.swap
  rw [integral_integral_swap (f := fun θ : ℝ => fun x : ℝ => Real.log ‖circleMap c R θ - (x : ℂ)‖) hiswap]
  change (2 * Real.pi)⁻¹ * (∫ x : ℝ, ∫ θ in Icc 0 (2 * Real.pi),
      Real.log ‖circleMap c R θ - (x : ℂ)‖ ∂volume ∂μ) = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hsupp] with x hx
  have hh := hmean x hx
  unfold Real.circleAverage at hh
  rw [intervalIntegral.integral_of_le (by positivity), restrict_Ioc_eq_restrict_Icc] at hh
  exact hh

/-- The local logarithmic weighted modulus has the exact circle mean away from roots and support. -/
theorem circleAverage_log_weightedPolynomial_of_avoids
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hK : IsCompact μ.support)
    (N : ℕ) (p : Polynomial ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hsep : ∀ x ∈ μ.support, R < ‖c - (x : ℂ)‖)
    (hroots : ∀ z ∈ Metric.closedBall c R, p.eval z ≠ 0) :
    Real.circleAverage (fun z : ℂ => Real.log ‖p.eval z‖ - (N : ℝ) * logPotential μ z) c R =
      Real.log ‖p.eval c‖ - (N : ℝ) * logPotential μ c := by
  have hpmean : Real.circleAverage (fun z : ℂ => Real.log ‖p.eval z‖) c R = Real.log ‖p.eval c‖ := by
    have ha : AnalyticOnNhd ℂ (fun z : ℂ => p.eval z) (Metric.closedBall c |R|) :=
      analyticOnNhd_id.aeval_polynomial p
    apply ha.circleAverage_log_norm_of_ne_zero
    simpa only [abs_of_pos hR] using hroots
  have hU := circleIntegrable_logPotential_of_avoids_support μ hK c R hR hsep
  have hUN : CircleIntegrable (fun z : ℂ => (N : ℝ) * logPotential μ z) c R :=
    hU.const_mul (N : ℝ)
  change Real.circleAverage ((fun z : ℂ => Real.log ‖p.eval z‖) -
    (fun z : ℂ => (N : ℝ) * logPotential μ z)) c R = _
  rw [Real.circleAverage_sub (f₁ := fun z : ℂ => Real.log ‖p.eval z‖)
    (f₂ := fun z : ℂ => (N : ℝ) * logPotential μ z)
    (circleIntegrable_log_norm_polynomial p c R) hUN]
  change Real.circleAverage (fun z : ℂ => Real.log ‖p.eval z‖) c R -
    Real.circleAverage (fun z : ℂ => (N : ℝ) • logPotential μ z) c R = _
  rw [Real.circleAverage_fun_smul, hpmean, circleAverage_logPotential_of_avoids_support μ hK c R hR hsep]
  rfl

end HeatFlow

