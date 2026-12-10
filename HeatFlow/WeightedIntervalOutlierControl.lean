module

public import HeatFlow.WeightedIntervalBernsteinMarkov
public import HeatFlow.PolynomialLogPotential
public import HeatFlow.LogPotential
import HeatFlow.DiskPotentialPortmanteau
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Topology

namespace HeatFlow

/-- At the positive degrees `n + 1` of Eq. (50), its subexponential weighted
squared-integral bound gives the same subexponential rate for the weighted supremum. -/
theorem eventually_weightedArcsinePolynomialSup_le_exp_of_normSq (R : ℝ) (hR : 0 < R)
    (U : ℂ → ℝ) (hU : Continuous U) (p : ℕ → Polynomial ℂ)
    (hdegree : ∀ n, (p n).natDegree ≤ n + 1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      weightedPolynomialNormSq (complexArcsineMeasure R) U (n + 1) (p n) ≤
        Real.exp (ε * (n : ℝ))) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      weightedArcsinePolynomialSup R U (n + 1) (p n) ≤ Real.exp (η * (n : ℝ)) := by
  let a := η / 4
  have ha : 0 < a := by dsimp only [a]; positivity
  have he : 0 < Real.exp a - 1 := by
    apply sub_pos.mpr
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr ha
  obtain ⟨C, hC, hsup⟩ := weightedArcsinePolynomialSup_le_arcsine R hR U hU
    (Real.exp a - 1) he
  have hlimit : Tendsto (fun n : ℕ => Real.exp ((2 * a) * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  filter_upwards [hbound (2 * a) (by positivity), hlimit.eventually_ge_atTop (C * Real.exp a)]
    with n hn hconst
  have hsqrt : Real.sqrt (Real.exp ((2 * a) * (n : ℝ))) = Real.exp (a * (n : ℝ)) := by
    rw [show (2 * a) * (n : ℝ) = a * (n : ℝ) + a * (n : ℝ) by ring,
      Real.exp_add, ← pow_two, Real.sqrt_sq (Real.exp_nonneg _)]
  have hpow : (1 + (Real.exp a - 1)) ^ (n + 1) =
      Real.exp a * Real.exp (a * (n : ℝ)) := by
    rw [show 1 + (Real.exp a - 1) = Real.exp a by ring, pow_succ, ← Real.exp_nat_mul,
      mul_comm (n : ℝ) a, mul_comm]
  calc
    _ ≤ C * (1 + (Real.exp a - 1)) ^ (n + 1) *
          Real.sqrt (weightedPolynomialNormSq (complexArcsineMeasure R) U (n + 1) (p n)) :=
      hsup (n + 1) (p n) (hdegree n)
    _ ≤ C * (1 + (Real.exp a - 1)) ^ (n + 1) * Real.sqrt (Real.exp ((2 * a) * (n : ℝ))) := by
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn)
      positivity
    _ = C * Real.exp a * Real.exp ((2 * a) * (n : ℝ)) := by
      rw [hpow, hsqrt, show (2 * a) * (n : ℝ) = a * (n : ℝ) + a * (n : ℝ) by ring, Real.exp_add]
      ring
    _ ≤ Real.exp ((2 * a) * (n : ℝ)) * Real.exp ((2 * a) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hconst (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [a]
      ring


private theorem integral_complexArcsine_eq_cos (R : ℝ) (hR : 0 < R)
    {f : ℂ → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂complexArcsineMeasure R) =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (↑(R * Real.cos θ) : ℂ) := by
  rw [complexArcsineMeasure, integral_map Complex.measurable_ofReal.aemeasurable
    hf.aestronglyMeasurable, integral_arcsine_scale R hR, integral_arcsine_one_eq_integral_cos]

private theorem complexArcsineMeasure_eq_cos_map (R : ℝ) (hR : 0 < R) :
    complexArcsineMeasure R = ENNReal.ofReal (1 / Real.pi) •
      ((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).map (fun θ => (↑(R * Real.cos θ) : ℂ)) := by
  let _ := complexArcsineMeasure_probability R hR
  have hcos : Measurable (fun θ => (↑(R * Real.cos θ) : ℂ)) := by fun_prop
  ext s hs
  have hfinite :
      (ENNReal.ofReal (1 / Real.pi) •
        ((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).map
          (fun θ => (↑(R * Real.cos θ) : ℂ))) s ≠ ∞ := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply hcos hs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfinite).mp
  have hv := integral_complexArcsine_eq_cos R hR
    ((measurable_const : Measurable (fun _ : ℂ => (1 : ℝ))).indicator hs)
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_map hcos.aemeasurable
    ((measurable_const : Measurable (fun _ : ℂ => (1 : ℝ))).indicator hs).aestronglyMeasurable] at hv
  simpa only [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one, measureReal_def,
    smul_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / Real.pi)]
    using hv

/-- The Joukowsky map with real image interval `[-R,R]` on the unit circle. -/
def intervalJoukowsky (R : ℝ) (w : ℂ) : ℂ :=
  ((R : ℂ) / 2) * (w + w⁻¹)

private theorem intervalJoukowsky_unit (R : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    intervalJoukowsky R w = (↑(R * w.re) : ℂ) := by
  rw [intervalJoukowsky, Complex.inv_eq_conj hw, Complex.ofReal_mul, Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.conj_re,
    Complex.conj_im]
  constructor <;> ring

theorem intervalJoukowsky_circleMap (R θ : ℝ) :
    intervalJoukowsky R (circleMap 0 1 θ) = (↑(R * Real.cos θ) : ℂ) := by
  rw [intervalJoukowsky_unit R (by simp), circleMap_zero_re, one_mul]

/-- Each complex number has a Joukowsky lift of modulus at least one. -/
theorem exists_intervalJoukowsky_lift (R : ℝ) (hR : 0 < R) (z : ℂ) :
    ∃ w : ℂ, 1 ≤ ‖w‖ ∧ intervalJoukowsky R w = z := by
  let u := z / (R : ℂ)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 2 - 1) (n := 2) (by decide)
  let a := u + s
  let b := u - s
  have hab : a * b = 1 := by
    dsimp only [a, b]
    calc
      _ = u ^ 2 - s ^ 2 := by ring
      _ = 1 := by rw [hs]; ring
  have ha : a ≠ 0 := by
    intro h
    simp [h] at hab
  have hinv : a⁻¹ = b := by
    apply mul_right_cancel₀ ha
    rw [inv_mul_cancel₀ ha, mul_comm b a, hab]
  have hz : intervalJoukowsky R a = z := by
    rw [intervalJoukowsky, hinv]
    dsimp only [a, b, u]
    have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp
    ring
  by_cases hw : 1 ≤ ‖a‖
  · exact ⟨a, hw, hz⟩
  · refine ⟨a⁻¹, ?_, ?_⟩
    · rw [norm_inv, one_le_inv₀ (norm_pos_iff.mpr ha)]
      exact (lt_of_not_ge hw).le
    · simpa only [intervalJoukowsky, inv_inv, add_comm] using hz


private theorem intervalIntegrable_cos_of_circleIntegrable (R : ℝ) {f : ℂ → ℝ}
    (hf : CircleIntegrable (fun w => f (intervalJoukowsky R w)) 0 1) :
    IntervalIntegrable (fun θ => f (↑(R * Real.cos θ) : ℂ)) volume 0 Real.pi := by
  unfold CircleIntegrable at hf
  simp only [intervalJoukowsky_circleMap] at hf
  apply hf.mono_set'
  rw [uIoc_of_le Real.pi_pos.le, uIoc_of_le (by positivity : 0 ≤ 2 * Real.pi)]
  exact Ioc_subset_Ioc le_rfl (by linarith [Real.pi_pos])

theorem integral_complexArcsine_eq_joukowsky_circleAverage (R : ℝ) (hR : 0 < R)
    {f : ℂ → ℝ} (hm : Measurable f)
    (hf : CircleIntegrable (fun w => f (intervalJoukowsky R w)) 0 1) :
    (∫ z, f z ∂complexArcsineMeasure R) = Real.circleAverage (fun w => f (intervalJoukowsky R w)) 0 1 := by
  have h₁ := intervalIntegrable_cos_of_circleIntegrable R hf
  unfold CircleIntegrable at hf
  simp only [intervalJoukowsky_circleMap] at hf
  have h₂ : IntervalIntegrable (fun θ => f (↑(R * Real.cos θ) : ℂ))
      volume Real.pi (2 * Real.pi) := by
    apply hf.mono_set'
    rw [uIoc_of_le (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi),
      uIoc_of_le (by positivity : 0 ≤ 2 * Real.pi)]
    exact Ioc_subset_Ioc Real.pi_pos.le le_rfl
  have hflip :
      (∫ θ in Real.pi..(2 * Real.pi), f (↑(R * Real.cos θ) : ℂ)) =
        ∫ θ in (0 : ℝ)..Real.pi, f (↑(R * Real.cos θ) : ℂ) := by
    have h := intervalIntegral.integral_comp_sub_left
      (f := fun θ => f (↑(R * Real.cos θ) : ℂ)) (a := Real.pi) (b := 2 * Real.pi) (2 * Real.pi)
    simpa only [Real.cos_two_pi_sub, sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] using h
  rw [integral_complexArcsine_eq_cos R hR hm, Real.circleAverage_def]
  simp only [intervalJoukowsky_circleMap, smul_eq_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, hflip]
  field_simp
  ring

theorem log_norm_joukowsky_eq_codiscreteWithin (R : ℝ) (hR : 0 < R) {w : ℂ}
    (hw : w ≠ 0) :
    (fun v => Real.log ‖intervalJoukowsky R v - intervalJoukowsky R w‖) =ᶠ[
      codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|)]
    (fun v => (Real.log ‖v - w‖ + Real.log ‖v - w⁻¹‖) + Real.log (R / 2)) := by
  have hw₁ : {w}ᶜ ∈ codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|) :=
    compl_singleton_mem_codiscreteWithin w
  have hw₂ : {w⁻¹}ᶜ ∈ codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|) :=
    compl_singleton_mem_codiscreteWithin w⁻¹
  filter_upwards [self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|), hw₁, hw₂]
    with v hv hvw hvwi
  have hvn : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hvn
  have hvw' : v - w ≠ 0 := sub_ne_zero.mpr (by simpa [Set.mem_compl_iff] using hvw)
  have hvwi' : v - w⁻¹ ≠ 0 := sub_ne_zero.mpr (by simpa [Set.mem_compl_iff] using hvwi)
  have hfac : intervalJoukowsky R v - intervalJoukowsky R w =
      ((R : ℂ) / 2) * (v - w) * (v - w⁻¹) / v := by
    unfold intervalJoukowsky
    field_simp
    ring
  have hnorm : ‖intervalJoukowsky R v - intervalJoukowsky R w‖ =
      (R / 2) * ‖v - w‖ * ‖v - w⁻¹‖ := by
    rw [hfac]
    simp only [norm_div, norm_mul, hvn, div_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hR.le]
    norm_num
  rw [hnorm, Real.log_mul (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hvw'))
    (norm_ne_zero_iff.mpr hvwi'), Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hvw')]
  ring

private theorem circleIntegrable_log_norm_joukowsky_sub (R : ℝ) (hR : 0 < R) {w : ℂ}
    (hw : w ≠ 0) :
    CircleIntegrable (fun v => Real.log ‖intervalJoukowsky R v - intervalJoukowsky R w‖) 0 1 :=
  CircleIntegrable.congr_codiscreteWithin (log_norm_joukowsky_eq_codiscreteWithin R hR hw).symm
    (((circleIntegrable_log_norm_sub_const 1).add (circleIntegrable_log_norm_sub_const 1)).add
      (circleIntegrable_const _ 0 1))

/-- The logarithmic distance to any complex point is integrable against the
actual arcsine law, including when the point is an endpoint. -/
theorem integrable_log_norm_sub_complexArcsine (R : ℝ) (hR : 0 < R) (z : ℂ) :
    Integrable (fun x => Real.log ‖x - z‖) (complexArcsineMeasure R) := by
  obtain ⟨w, hw, rfl⟩ := exists_intervalJoukowsky_lift R hR z
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
  have hm : Measurable (fun x : ℂ => Real.log ‖x - intervalJoukowsky R w‖) := by fun_prop
  have hcos : Measurable (fun θ => (↑(R * Real.cos θ) : ℂ)) := by fun_prop
  rw [complexArcsineMeasure_eq_cos_map R hR]
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply (integrable_map_measure hm.aestronglyMeasurable hcos.aemeasurable).mpr
  change IntegrableOn (fun θ => Real.log ‖(↑(R * Real.cos θ) : ℂ) - intervalJoukowsky R w‖)
    (Ioc 0 Real.pi)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
    (intervalIntegrable_cos_of_circleIntegrable R
      (f := fun x => Real.log ‖x - intervalJoukowsky R w‖)
      (circleIntegrable_log_norm_joukowsky_sub R hR hw0))

/-- The actual arcsine logarithmic mean for a point with exterior Joukowsky
lift `w`. The same formula includes the interval and its endpoints when
`‖w‖ = 1`. -/
theorem integral_log_norm_sub_complexArcsine_joukowsky (R : ℝ) (hR : 0 < R)
    (w : ℂ) (hw : 1 ≤ ‖w‖) :
    (∫ x, Real.log ‖x - intervalJoukowsky R w‖ ∂complexArcsineMeasure R) =
      Real.log (R / 2) + Real.log ‖w‖ := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
  have hinv : |‖w⁻¹‖| ≤ 1 := by
    rw [abs_of_nonneg (norm_nonneg _), norm_inv]
    exact inv_le_one_of_one_le₀ hw
  have hnorm : 1 ≤ |‖w‖| := by simpa only [abs_of_nonneg (norm_nonneg _)] using hw
  rw [integral_complexArcsine_eq_joukowsky_circleAverage R hR (by fun_prop)
    (circleIntegrable_log_norm_joukowsky_sub R hR hw0),
    Real.circleAverage_congr_codiscreteWithin (log_norm_joukowsky_eq_codiscreteWithin R hR hw0)
      (by norm_num)]
  change Real.circleAverage (((fun v : ℂ => Real.log ‖v - w‖) +
    (fun v : ℂ => Real.log ‖v - w⁻¹‖)) + fun _ => Real.log (R / 2)) 0 1 = _
  have h₁ := circleIntegrable_log_norm_sub_const (a := w) (c := 0) 1
  have h₂ := circleIntegrable_log_norm_sub_const (a := w⁻¹) (c := 0) 1
  rw [Real.circleAverage_add (h₁.add h₂) (circleIntegrable_const _ 0 1),
    Real.circleAverage_add h₁ h₂, Real.circleAverage_const,
    circleAverage_log_norm_sub_const_eq_posLog, circleAverage_log_norm_sub_const_eq_posLog,
    Real.posLog_eq_log hnorm, (Real.posLog_eq_zero_iff _).mpr hinv]
  ring


/-- The excess of the arcsine logarithmic mean over the interval's equilibrium constant. -/
def arcsineLogExcess (R : ℝ) (z : ℂ) : ℝ :=
  (∫ x, Real.log ‖x - z‖ ∂complexArcsineMeasure R) - Real.log (R / 2)

theorem arcsineLogExcess_intervalJoukowsky (R : ℝ) (hR : 0 < R) (w : ℂ) (hw : 1 ≤ ‖w‖) :
    arcsineLogExcess R (intervalJoukowsky R w) = Real.log ‖w‖ := by
  rw [arcsineLogExcess, integral_log_norm_sub_complexArcsine_joukowsky R hR w hw]
  ring

theorem arcsineLogExcess_nonneg (R : ℝ) (hR : 0 < R) (z : ℂ) : 0 ≤ arcsineLogExcess R z := by
  obtain ⟨w, hw, rfl⟩ := exists_intervalJoukowsky_lift R hR z
  rw [arcsineLogExcess_intervalJoukowsky R hR w hw]
  exact Real.log_nonneg hw

theorem arcsineLogExcess_eq_zero_of_mem (R : ℝ) (hR : 0 < R) {z : ℂ} (hz : z ∈ arcsineInterval R) :
    arcsineLogExcess R z = 0 := by
  obtain ⟨x, hx, rfl⟩ := hz
  have h₁ : -1 ≤ x / R := by
    apply (le_div_iff₀ hR).mpr
    simpa only [neg_one_mul] using hx.1
  have h₂ : x / R ≤ 1 := by
    apply (div_le_iff₀ hR).mpr
    simpa only [one_mul] using hx.2
  let w := circleMap 0 1 (Real.arccos (x / R))
  have hw : ‖w‖ = 1 := by simp [w]
  have hxw : intervalJoukowsky R w = (x : ℂ) := by
    dsimp only [w]
    rw [intervalJoukowsky_circleMap, Real.cos_arccos h₁ h₂, mul_comm R, div_mul_cancel₀ _ hR.ne']
  rw [← hxw, arcsineLogExcess_intervalJoukowsky R hR w hw.ge, hw, Real.log_one]

theorem log_max_one_norm_div_le_arcsineLogExcess (R : ℝ) (hR : 0 < R) (z : ℂ) :
    Real.log (max 1 (‖z‖ / R)) ≤ arcsineLogExcess R z := by
  obtain ⟨w, hw, rfl⟩ := exists_intervalJoukowsky_lift R hR z
  rw [arcsineLogExcess_intervalJoukowsky R hR w hw]
  have hinv : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
  apply max_le hw
  apply (div_le_iff₀ hR).mpr
  calc
    ‖intervalJoukowsky R w‖ = (R / 2) * ‖w + w⁻¹‖ := by
      simp [intervalJoukowsky, Real.norm_eq_abs, abs_of_nonneg hR.le]
    _ ≤ (R / 2) * (‖w‖ + ‖w⁻¹‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ ‖w‖ * R := by nlinarith [mul_le_mul_of_nonneg_left (hinv.trans hw) hR.le]

private theorem nullSingletonClass_complexArcsineMeasure (R : ℝ) :
    NullSingletonClass (complexArcsineMeasure R) := by
  constructor
  intro z
  rw [complexArcsineMeasure, Measure.map_apply Complex.measurable_ofReal (measurableSet_singleton z)]
  apply measure_mono_null (t := ({z.re} : Set ℝ))
  · intro x hx
    change (x : ℂ) = z at hx
    simpa only [Set.mem_singleton_iff, Complex.ofReal_re] using congrArg Complex.re hx
  · exact (withDensity_absolutelyContinuous _ _) (measure_singleton z.re)

theorem ae_polynomial_eval_ne_zero_complexArcsine (R : ℝ) (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∀ᵐ x ∂complexArcsineMeasure R, p.eval x ≠ 0 := by
  let _ := nullSingletonClass_complexArcsineMeasure R
  apply ae_iff.mpr
  apply measure_mono_null (t := (↑p.roots.toFinset : Set ℂ))
  · intro x hx
    have hroot : p.IsRoot x := not_not.mp hx
    simpa only [Finset.mem_coe, Multiset.mem_toFinset] using (Polynomial.mem_roots hp).mpr hroot
  · exact p.roots.toFinset.finite_toSet.measure_zero _

/-- Fubini identifies the mean normalized polynomial log on the interval with
the integral of the arcsine excess over the actual empirical zero measure. -/
theorem integral_polynomialLogPotential_complexArcsine (R : ℝ) (hR : 0 < R)
    (N : Size) (p : Polynomial ℂ) (hp : p.Monic) (hdegree : p.natDegree = (N : ℕ)) :
    Integrable (polynomialLogPotential N p) (complexArcsineMeasure R) ∧
      (∫ x, polynomialLogPotential N p x ∂complexArcsineMeasure R) =
        Real.log (R / 2) + ∫ z, arcsineLogExcess R z ∂zeroMeasure N p := by
  let _ := complexArcsineMeasure_probability R hR
  let _ := isProbabilityMeasure_zeroMeasure N p hdegree
  let k : ℂ × ℂ → ℝ := fun q => Real.log ‖q.2 - q.1‖
  have hm : Measurable k := by dsimp only [k]; fun_prop
  have hi : Integrable k ((zeroMeasure N p).prod (complexArcsineMeasure R)) :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨
      ae_of_all _ (integrable_log_norm_sub_complexArcsine R hR),
      integrable_real_zeroMeasure N p _⟩
  have hae : polynomialLogPotential N p =ᵐ[complexArcsineMeasure R]
      fun x => ∫ z, Real.log ‖x - z‖ ∂zeroMeasure N p := by
    filter_upwards [ae_polynomial_eval_ne_zero_complexArcsine R p hp.ne_zero] with x hx
    rw [polynomialLogPotential, log_norm_eval_eq_rootLogSum hp hx, integral_log_norm_zeroMeasure]
  refine ⟨hi.integral_prod_right.congr hae.symm, ?_⟩
  calc
    _ = ∫ x, ∫ z, Real.log ‖x - z‖ ∂zeroMeasure N p ∂complexArcsineMeasure R := integral_congr_ae hae
    _ = ∫ z, ∫ x, Real.log ‖x - z‖ ∂complexArcsineMeasure R ∂zeroMeasure N p :=
      (integral_integral_swap (f := fun z x => Real.log ‖x - z‖) hi).symm
    _ = ∫ z, Real.log (R / 2) + arcsineLogExcess R z ∂zeroMeasure N p := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by unfold arcsineLogExcess; ring
    _ = _ := by
      rw [integral_add (integrable_const _) (integrable_real_zeroMeasure N p _)]
      simp

/-- The reference logarithmic potential has exactly the arcsine equilibrium
mean whenever its real probability measure is supported on the interval. -/
theorem integral_logPotential_complexArcsine (R : ℝ) (hR : 0 < R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (-R) R) :
    (∫ x, logPotential μ x ∂complexArcsineMeasure R) = Real.log (R / 2) := by
  let _ := complexArcsineMeasure_probability R hR
  let k : ℝ × ℂ → ℝ := fun q => Real.log ‖q.2 - (q.1 : ℂ)‖
  have hm : Measurable k := by dsimp only [k]; fun_prop
  have hmass : ∀ᵐ x ∂complexArcsineMeasure R, x ∈ arcsineInterval R :=
    mem_ae_iff.mpr (complexArcsineMeasure_compl_interval R)
  have hmean (y : ℝ) (hy : y ∈ Icc (-R) R) :
      (∫ x, Real.log ‖x - (y : ℂ)‖ ∂complexArcsineMeasure R) = Real.log (R / 2) :=
    sub_eq_zero.mp (arcsineLogExcess_eq_zero_of_mem R hR ⟨y, hy, rfl⟩)
  have hupper (y : ℝ) (hy : y ∈ Icc (-R) R) (x : ℂ) (hx : x ∈ arcsineInterval R) :
      Real.log ‖x - (y : ℂ)‖ ≤ 2 * R := by
    obtain ⟨a, ha, rfl⟩ := hx
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hdist : |a - y| ≤ 2 * R := by
      rw [abs_le]
      exact ⟨by linarith [ha.1, hy.2], by linarith [ha.2, hy.1]⟩
    by_cases he : |a - y| = 0
    · rw [he, Real.log_zero]
      positivity
    · have hh := Real.log_le_sub_one_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm he))
      linarith
  have hbound (y : ℝ) (hy : y ∈ Icc (-R) R) :
      (∫ x, ‖k (y, x)‖ ∂complexArcsineMeasure R) ≤ 4 * R - Real.log (R / 2) := by
    have hint := integrable_log_norm_sub_complexArcsine R hR (y : ℂ)
    calc
      _ ≤ ∫ x, 4 * R - k (y, x) ∂complexArcsineMeasure R := by
        apply integral_mono_ae hint.norm ((integrable_const _).sub hint)
        filter_upwards [hmass] with x hx
        have hu := hupper y hy x hx
        change ‖Real.log ‖x - (y : ℂ)‖‖ ≤ 4 * R - Real.log ‖x - (y : ℂ)‖
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      _ = _ := by
        rw [integral_sub (integrable_const _) hint, hmean y hy]
        simp
  have hi : Integrable k (μ.prod (complexArcsineMeasure R)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun y => integrable_log_norm_sub_complexArcsine R hR (y : ℂ)), ?_⟩
    apply (integrable_const (4 * R - Real.log (R / 2))).mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hμ] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hbound y hy
  calc
    _ = ∫ y, ∫ x, Real.log ‖x - (y : ℂ)‖ ∂complexArcsineMeasure R ∂μ :=
      (integral_integral_swap (f := fun (y : ℝ) (x : ℂ) => Real.log ‖x - (y : ℂ)‖) hi).symm
    _ = ∫ _ : ℝ, Real.log (R / 2) ∂μ := integral_congr_ae (hμ.mono fun y hy => hmean y hy)
    _ = _ := by simp


/-- Eq. (50) forces the average excess over the arcsine equilibrium level to
vanish, with no bound on individual roots. -/
theorem tendsto_integral_arcsineLogExcess_zeroMeasure_of_weightedNormSq (R : ℝ) (hR : 0 < R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (-R) R)
    (hU : Continuous (logPotential μ)) (p : ℕ → Polynomial ℂ)
    (hmonic : ∀ n, (p n).Monic) (hdegree : ∀ n, (p n).natDegree = n + 1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      weightedPolynomialNormSq (complexArcsineMeasure R) (logPotential μ) (n + 1) (p n) ≤
        Real.exp (ε * (n : ℝ))) :
    Tendsto (fun n : ℕ => ∫ z, arcsineLogExcess R z ∂zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (p n))
      atTop (𝓝 0) := by
  let _ := complexArcsineMeasure_probability R hR
  have hmem : ∀ᵐ x ∂complexArcsineMeasure R, x ∈ arcsineInterval R :=
    mem_ae_iff.mpr (complexArcsineMeasure_compl_interval R)
  have hintU : Integrable (logPotential μ) (complexArcsineMeasure R) := by
    have h := hU.continuousOn.integrableOn_compact (μ := complexArcsineMeasure R)
      (isCompact_arcsineInterval R)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at h
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le
      (integral_nonneg (arcsineLogExcess_nonneg R hR))
  · intro a ha
    let η := a / 2
    have hη : 0 < η := half_pos ha
    have hsub := eventually_weightedArcsinePolynomialSup_le_exp_of_normSq R hR (logPotential μ)
      hU p (fun n => (hdegree n).le) hbound η hη
    filter_upwards [hsub] with n hn
    let N : Size := ⟨n + 1, Nat.succ_pos n⟩
    have hN : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hbdd : BddAbove
        ((fun x => ‖(p n).eval x‖ * Real.exp (-((n + 1 : ℕ) : ℝ) * logPotential μ x)) ''
          arcsineInterval R) := by
      have hc : Continuous (fun x => ‖(p n).eval x‖ *
          Real.exp (-((n + 1 : ℕ) : ℝ) * logPotential μ x)) :=
        ((p n).continuous.norm).mul (Real.continuous_exp.comp (hU.const_mul _))
      exact ((isCompact_arcsineInterval R).image hc).bddAbove
    have hlog : ∀ᵐ x ∂complexArcsineMeasure R,
        polynomialLogPotential N (p n) x - logPotential μ x ≤ η := by
      filter_upwards [hmem, ae_polynomial_eval_ne_zero_complexArcsine R (p n) (hmonic n).ne_zero]
        with x hx hpx
      have hs := (le_csSup hbdd (mem_image_of_mem
        (fun x => ‖(p n).eval x‖ * Real.exp (-((n + 1 : ℕ) : ℝ) * logPotential μ x)) hx)).trans hn
      have hl := Real.log_le_log (mul_pos (norm_pos_iff.mpr hpx) (Real.exp_pos _)) hs
      rw [Real.log_mul (norm_ne_zero_iff.mpr hpx) (Real.exp_ne_zero _), Real.log_exp,
        Real.log_exp] at hl
      unfold polynomialLogPotential
      change ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log ‖(p n).eval x‖ - logPotential μ x ≤ η
      rw [← div_eq_inv_mul, sub_le_iff_le_add, div_le_iff₀ hN]
      have hη' : η * (n : ℝ) ≤ η * ((n + 1 : ℕ) : ℝ) := by
        gcongr
        exact Nat.le_succ n
      linarith
    have hI := integral_polynomialLogPotential_complexArcsine R hR N (p n) (hmonic n) (hdegree n)
    have hle := integral_mono_ae (hI.1.sub hintU) (integrable_const η) hlog
    change (∫ x, polynomialLogPotential N (p n) x - logPotential μ x ∂complexArcsineMeasure R) ≤ _ at hle
    rw [integral_sub hI.1 hintU, hI.2, integral_logPotential_complexArcsine R hR μ hμ] at hle
    simp only [add_sub_cancel_left, integral_const, probReal_univ, one_smul] at hle
    exact hle.trans_lt (half_lt_self ha)

/-- In particular, the actual empirical zeros have a vanishing logarithmic
radius moment beyond the interval radius. -/
theorem tendsto_integral_log_max_one_norm_div_zeroMeasure_of_weightedNormSq (R : ℝ) (hR : 0 < R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (-R) R)
    (hU : Continuous (logPotential μ)) (p : ℕ → Polynomial ℂ)
    (hmonic : ∀ n, (p n).Monic) (hdegree : ∀ n, (p n).natDegree = n + 1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      weightedPolynomialNormSq (complexArcsineMeasure R) (logPotential μ) (n + 1) (p n) ≤
        Real.exp (ε * (n : ℝ))) :
    Tendsto (fun n : ℕ => ∫ z, Real.log (max 1 (‖z‖ / R))
      ∂zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (p n)) atTop (𝓝 0) := by
  have h := tendsto_integral_arcsineLogExcess_zeroMeasure_of_weightedNormSq R hR μ hμ hU p
    hmonic hdegree hbound
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le
      (integral_nonneg (fun _ => Real.log_nonneg (le_max_left _ _)))
  · intro a ha
    filter_upwards [(tendsto_order.mp h).2 a ha] with n hn
    let N : Size := ⟨n + 1, Nat.succ_pos n⟩
    exact (integral_mono (integrable_real_zeroMeasure N (p n) _)
      (integrable_real_zeroMeasure N (p n) _) (log_max_one_norm_div_le_arcsineLogExcess R hR)).trans_lt hn


private theorem intervalJoukowsky_mem_arcsineInterval_of_norm_eq_one (R : ℝ) (hR : 0 < R)
    (w : ℂ) (hw : ‖w‖ = 1) :
    intervalJoukowsky R w ∈ arcsineInterval R := by
  rw [intervalJoukowsky_unit R hw]
  have h := abs_le.mp ((Complex.abs_re_le_norm w).trans_eq hw)
  refine ⟨R * w.re, ⟨?_, ?_⟩, rfl⟩
  · simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left h.1 hR.le
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left h.2 hR.le

private theorem infDist_intervalJoukowsky_le (R : ℝ) (hR : 0 < R) (w : ℂ) (hw : 1 ≤ ‖w‖) :
    Metric.infDist (intervalJoukowsky R w) (arcsineInterval R) ≤ R * (‖w‖ - 1) := by
  let r := ‖w‖
  have hr : 0 < r := zero_lt_one.trans_le hw
  let v := w / (r : ℂ)
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.le]
    exact div_self hr.ne'
  have hfirst : ‖w - v‖ = r - 1 := by
    have hsub : w - v = (↑(1 - r⁻¹) : ℂ) * w := by
      simp only [v, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv, div_eq_mul_inv]
      ring
    have hcoef : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hw)
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoef]
    change (1 - r⁻¹) * r = r - 1
    rw [sub_mul, one_mul, inv_mul_cancel₀ hr.ne']
  have hsecond : ‖w⁻¹ - v⁻¹‖ ≤ r - 1 := by
    have hsub : w⁻¹ - v⁻¹ = (↑(1 - r) : ℂ) * w⁻¹ := by
      dsimp only [v]
      rw [inv_div]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, div_eq_mul_inv]
      ring
    have hcoef : 1 - r ≤ 0 := sub_nonpos.mpr hw
    rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hcoef, neg_sub]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hw) (inv_le_one_of_one_le₀ hw)
  calc
    _ ≤ dist (intervalJoukowsky R w) (intervalJoukowsky R v) :=
      Metric.infDist_le_dist_of_mem (intervalJoukowsky_mem_arcsineInterval_of_norm_eq_one R hR v hv)
    _ = (R / 2) * ‖(w - v) + (w⁻¹ - v⁻¹)‖ := by
      rw [dist_eq_norm, intervalJoukowsky, intervalJoukowsky, ← mul_sub]
      rw [show w + w⁻¹ - (v + v⁻¹) = (w - v) + (w⁻¹ - v⁻¹) by ring]
      simp [Real.norm_eq_abs, abs_of_nonneg hR.le]
    _ ≤ (R / 2) * (‖w - v‖ + ‖w⁻¹ - v⁻¹‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := by
      rw [hfirst]
      have h := mul_le_mul_of_nonneg_left hsecond (by positivity : 0 ≤ R / 2)
      linarith

theorem log_one_add_infDist_arcsineInterval_div_le_arcsineLogExcess (R : ℝ) (hR : 0 < R) (z : ℂ) :
    Real.log (1 + Metric.infDist z (arcsineInterval R) / R) ≤ arcsineLogExcess R z := by
  obtain ⟨w, hw, rfl⟩ := exists_intervalJoukowsky_lift R hR z
  rw [arcsineLogExcess_intervalJoukowsky R hR w hw]
  have hp : 0 ≤ Metric.infDist (intervalJoukowsky R w) (arcsineInterval R) := Metric.infDist_nonneg
  apply Real.log_le_log (by positivity)
  have h := (div_le_iff₀ hR).mpr (by
    simpa only [mul_comm] using infDist_intervalJoukowsky_le R hR w hw)
  linarith

/-- The actual zero mass a fixed positive distance from the interval tends to
zero. The logarithmic cost also controls roots at arbitrarily large distances. -/
theorem tendsto_zeroMeasure_off_arcsineInterval_of_weightedNormSq (R : ℝ) (hR : 0 < R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (-R) R)
    (hU : Continuous (logPotential μ)) (p : ℕ → Polynomial ℂ)
    (hmonic : ∀ n, (p n).Monic) (hdegree : ∀ n, (p n).natDegree = n + 1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      weightedPolynomialNormSq (complexArcsineMeasure R) (logPotential μ) (n + 1) (p n) ≤
        Real.exp (ε * (n : ℝ))) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (p n)
      {z : ℂ | δ ≤ Metric.infDist z (arcsineInterval R)}) atTop (𝓝 0) := by
  let S : Set ℂ := {z : ℂ | δ ≤ Metric.infDist z (arcsineInterval R)}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const (Metric.continuous_infDist_pt (arcsineInterval R))).measurableSet
  let b := Real.log (1 + δ / R)
  have hb : 0 < b := by
    apply Real.log_pos
    have h := div_pos hδ hR
    linarith
  let ν (n : ℕ) := zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (p n)
  have hν (n : ℕ) : IsProbabilityMeasure (ν n) :=
    isProbabilityMeasure_zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (p n) (hdegree n)
  have hin (n : ℕ) : b * (ν n).real S ≤ ∫ z, arcsineLogExcess R z ∂ν n := by
    have hpoint (z : ℂ) : S.indicator (fun _ => b) z ≤ arcsineLogExcess R z := by
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]
        apply le_trans _ (log_one_add_infDist_arcsineInterval_div_le_arcsineLogExcess R hR z)
        apply Real.log_le_log (by positivity)
        gcongr
        exact hz
      · rw [Set.indicator_of_notMem hz]
        exact arcsineLogExcess_nonneg R hR z
    have hp := integral_mono ((integrable_const b (μ := ν n)).indicator hS)
      (integrable_real_zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (p n) _) hpoint
    simpa only [integral_indicator_const b hS, smul_eq_mul, mul_comm] using hp
  have h := tendsto_integral_arcsineLogExcess_zeroMeasure_of_weightedNormSq R hR μ hμ hU p
    hmonic hdegree hbound
  change Tendsto (fun n => ν n S) atTop (𝓝 0)
  apply (ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top (ν n) S)).mp
  apply tendsto_order.mpr
  constructor
  · exact fun a ha => Eventually.of_forall fun _ => ha.trans_le ENNReal.toReal_nonneg
  · intro a ha
    filter_upwards [(tendsto_order.mp h).2 (b * a) (mul_pos hb ha)] with n hn
    change (ν n).real S < a
    exact (mul_lt_mul_iff_right₀ hb).mp ((hin n).trans_lt hn)

end HeatFlow
