module

public import HeatFlow.WeightedIntervalProjectedPotential
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Topology

namespace HeatFlow

private def intervalPoissonWeight (R s : ℝ) (z : ℂ) : ℝ :=
  (1 - s ^ 2) / (1 - 2 * s * (z.re / R) + s ^ 2)

private theorem norm_sub_ofReal_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (s : ℝ) :
    ‖z - (s : ℂ)‖ ^ 2 = 1 - 2 * s * z.re + s ^ 2 := by
  have h := congrArg (fun x : ℝ => x ^ 2) hz
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  nlinarith

private theorem intervalPoissonWeight_comp_joukowsky (R : ℝ) (hR : 0 < R) (s : ℝ) :
    Set.EqOn (fun v => intervalPoissonWeight R s (intervalJoukowsky R v))
      (poissonKernel 0 (s : ℂ)) (Metric.sphere 0 |(1 : ℝ)|) := by
  intro v hv
  obtain ⟨θ, rfl⟩ : v ∈ Set.range (circleMap 0 1) := by rwa [range_circleMap]
  have hnorm : ‖circleMap 0 1 θ‖ = 1 := by simp
  change intervalPoissonWeight R s (intervalJoukowsky R (circleMap 0 1 θ)) =
    poissonKernel 0 (s : ℂ) (circleMap 0 1 θ)
  rw [intervalJoukowsky_circleMap, intervalPoissonWeight, poissonKernel_def]
  simp only [sub_zero, Complex.ofReal_re, hnorm, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [norm_sub_ofReal_sq_of_norm_eq_one hnorm, circleMap_zero_re, one_mul]
  rw [mul_div_cancel_left₀ _ hR.ne']

private theorem intervalPoissonWeight_bound (R : ℝ) (hR : 0 < R)
    (s : ℝ) (hs : 0 < s) (hs' : s < 1) {z : ℂ} (hz : z ∈ arcsineInterval R) :
    ‖intervalPoissonWeight R s z‖ ≤ (1 - s ^ 2) / (1 - s) ^ 2 := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hxp : x / R ≤ 1 := (div_le_iff₀ hR).mpr (by simpa only [one_mul] using hx.2)
  have hsq : 0 < (1-s)^2 := sq_pos_of_pos (sub_pos.mpr hs')
  have hn : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hden : (1-s)^2 ≤ 1 - 2*s*(x/R) + s^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hxp hs.le]
  rw [intervalPoissonWeight, Complex.ofReal_re, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hn (hsq.le.trans hden))]
  exact div_le_div_of_nonneg_left hn hsq hden

private theorem intervalPoissonWeight_measurable (R s : ℝ) : Measurable (intervalPoissonWeight R s) := by
  unfold intervalPoissonWeight
  fun_prop

private theorem rightExterior_mem_ball {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (s : ℂ) ∈ Metric.ball 0 1 := by
  simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    using hs'

private theorem circleAverage_poisson_weighted_joukowsky_log (R : ℝ) (hR : 0 < R)
    (s : ℝ) (hs : 0 < s) (hs' : s < 1) (t : ℂ) (ht : ‖t‖ = 1) :
    Real.circleAverage (poissonKernel 0 (s : ℂ) *
      (fun v => Real.log ‖intervalJoukowsky R v - intervalJoukowsky R t‖)) 0 1 =
      (Real.log ‖(s : ℂ) - t‖ + Real.log ‖(s : ℂ) - t⁻¹‖) + Real.log (R / 2) := by
  let W := poissonKernel 0 (s : ℂ)
  let f : ℂ → ℝ := fun v => Real.log ‖v - t‖
  let g : ℂ → ℝ := fun v => Real.log ‖v - t⁻¹‖
  let c : ℂ → ℝ := fun _ => Real.log (R / 2)
  have hsball := rightExterior_mem_ball hs hs'
  have ht0 : t ≠ 0 := norm_pos_iff.mp (ht.symm ▸ zero_lt_one)
  have hwcont : ContinuousOn W (Metric.sphere 0 |(1 : ℝ)|) := by
    dsimp only [W]
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere (by
      simpa [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        using hs'.ne))
  have hf : CircleIntegrable f 0 1 := circleIntegrable_log_norm_sub_const 1
  have hg : CircleIntegrable g 0 1 := circleIntegrable_log_norm_sub_const 1
  have hc : CircleIntegrable c 0 1 := circleIntegrable_const _ _ _
  have hfavg : Real.circleAverage (W * f) 0 1 = Real.log ‖(s : ℂ) - t‖ := by
    dsimp only [W, f]
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    apply circleAverage_re_herglotzRieszKernel_mul_log _ hsball
    simpa only [Metric.mem_sphere, dist_zero_right] using ht
  have hgavg : Real.circleAverage (W * g) 0 1 = Real.log ‖(s : ℂ) - t⁻¹‖ := by
    dsimp only [W, g]
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    apply circleAverage_re_herglotzRieszKernel_mul_log _ hsball
    simp [norm_inv, ht]
  have hcavg : Real.circleAverage (W * c) 0 1 = Real.log (R / 2) := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul _ hsball
    exact InnerProductSpace.harmonicOnNhd_const _
  have hEq : (W * fun v => Real.log ‖intervalJoukowsky R v - intervalJoukowsky R t‖) =ᶠ[
      codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|)] W * ((f + g) + c) :=
    (log_norm_joukowsky_eq_codiscreteWithin R hR ht0).mono fun v hv =>
      congrArg (fun u => W v * u) hv
  change Real.circleAverage (W * _) 0 1 = _
  rw [Real.circleAverage_congr_codiscreteWithin hEq (by norm_num), mul_add, mul_add,
    Real.circleAverage_add ((hf.continuousOn_mul hwcont).add (hg.continuousOn_mul hwcont))
      (hc.continuousOn_mul hwcont),
    Real.circleAverage_add (hf.continuousOn_mul hwcont) (hg.continuousOn_mul hwcont),
    hfavg, hgavg, hcavg]

private theorem intervalPoissonWeight_circleIntegrable_log (R : ℝ) (hR : 0 < R)
    (s : ℝ) (hs : 0 < s) (hs' : s < 1) (t : ℂ) (ht : ‖t‖ = 1) :
    CircleIntegrable (fun v => intervalPoissonWeight R s (intervalJoukowsky R v) *
      Real.log ‖intervalJoukowsky R v - intervalJoukowsky R t‖) 0 1 := by
  have ht0 : t ≠ 0 := norm_pos_iff.mp (ht.symm ▸ zero_lt_one)
  have hwcont : ContinuousOn (poissonKernel 0 (s : ℂ)) (Metric.sphere 0 |(1 : ℝ)|) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere (by
      simpa [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        using hs'.ne))
  have hl : CircleIntegrable (fun v => Real.log ‖intervalJoukowsky R v - intervalJoukowsky R t‖) 0 1 :=
    CircleIntegrable.congr_codiscreteWithin (log_norm_joukowsky_eq_codiscreteWithin R hR ht0).symm
      (((circleIntegrable_log_norm_sub_const 1).add (circleIntegrable_log_norm_sub_const 1)).add
        (circleIntegrable_const _ 0 1))
  apply (circleIntegrable_congr (f₂ := poissonKernel 0 (s : ℂ) * _)
    (fun z hz => congrArg (fun a => a * Real.log ‖intervalJoukowsky R z - intervalJoukowsky R t‖)
      (intervalPoissonWeight_comp_joukowsky R hR s hz))).mpr
  exact hl.continuousOn_mul hwcont

private theorem arcsine_poisson_log_single_root (R : ℝ) (hR : 0 < R)
    (s : ℝ) (hs : 0 < s) (hs' : s < 1) {y : ℝ} (hy : y ∈ Icc (-R) R) :
    (∫ x, intervalPoissonWeight R s x * Real.log ‖x - (y : ℂ)‖ ∂complexArcsineMeasure R) =
      Real.log s + Real.log ((R / 2) * (s + s⁻¹) - y) := by
  have h₁ : -1 ≤ y/R := (le_div_iff₀ hR).mpr (by simpa only [neg_one_mul] using hy.1)
  have h₂ : y/R ≤ 1 := (div_le_iff₀ hR).mpr (by simpa only [one_mul] using hy.2)
  let t := circleMap 0 1 (Real.arccos (y/R))
  have ht : ‖t‖ = 1 := by simp [t]
  have hre : t.re = y/R := by
    dsimp only [t]
    rw [circleMap_zero_re, one_mul, Real.cos_arccos h₁ h₂]
  have hJ : intervalJoukowsky R t = (y : ℂ) := by
    dsimp only [t]
    rw [intervalJoukowsky_circleMap, Real.cos_arccos h₁ h₂, mul_comm R, div_mul_cancel₀ _ hR.ne']
  have hm : Measurable (fun x : ℂ => intervalPoissonWeight R s x * Real.log ‖x - (y : ℂ)‖) :=
    (intervalPoissonWeight_measurable R s).mul (by fun_prop)
  have hint := intervalPoissonWeight_circleIntegrable_log R hR s hs hs' t ht
  rw [hJ] at hint
  rw [integral_complexArcsine_eq_joukowsky_circleAverage R hR hm hint]
  have heq : Set.EqOn
      (fun v => intervalPoissonWeight R s (intervalJoukowsky R v) * Real.log ‖intervalJoukowsky R v - (y : ℂ)‖)
      (poissonKernel 0 (s : ℂ) * (fun v => Real.log ‖intervalJoukowsky R v - (y : ℂ)‖))
      (Metric.sphere 0 |(1 : ℝ)|) :=
    fun z hz => congrArg (fun a => a * Real.log ‖intervalJoukowsky R z - (y : ℂ)‖)
      (intervalPoissonWeight_comp_joukowsky R hR s hz)
  rw [Real.circleAverage_congr_sphere heq, ← hJ, circleAverage_poisson_weighted_joukowsky_log R hR s hs hs' t ht]
  have hinv : ‖(s : ℂ) - t⁻¹‖ = ‖(s : ℂ) - t‖ := by
    rw [Complex.inv_eq_conj ht]
    simpa only [map_sub, Complex.conj_ofReal] using Complex.norm_conj ((s : ℂ) - t)
  have hne : (s : ℂ) - t ≠ 0 := by
    intro h
    have hn := congrArg norm (sub_eq_zero.mp h)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, ht] at hn
    exact hs'.ne hn
  have hnorm := norm_ne_zero_iff.mpr hne
  have hprod : (R / 2) * ‖(s : ℂ) - t‖ ^ 2 = s * ((R / 2) * (s + s⁻¹) - y) := by
    rw [norm_sub_rev, norm_sub_ofReal_sq_of_norm_eq_one ht, hre]
    field_simp
    ring
  have hyext : 0 < (R / 2) * (s + s⁻¹) - y := by
    apply pos_of_mul_pos_left _ hs.le
    rw [mul_comm, ← hprod]
    positivity
  rw [hinv, ← Real.log_mul hnorm hnorm, ← pow_two, add_comm,
    ← Real.log_mul (by positivity : R / 2 ≠ 0) (pow_ne_zero 2 hnorm), hprod,
    Real.log_mul hs.ne' hyext.ne']


private theorem integrable_intervalLogKernel (R : ℝ) (hR : 0 < R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (-R) R) :
    Integrable (fun q : ℝ × ℂ => Real.log ‖q.2 - (q.1 : ℂ)‖)
      (μ.prod (complexArcsineMeasure R)) := by
  let _ := complexArcsineMeasure_probability R hR
  let k : ℝ × ℂ → ℝ := fun q => Real.log ‖q.2 - (q.1 : ℂ)‖
  have hm : Measurable k := by dsimp only [k]; fun_prop
  have hmass : ∀ᵐ x ∂complexArcsineMeasure R, x ∈ arcsineInterval R :=
    mem_ae_iff.mpr (complexArcsineMeasure_compl_interval R)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun y => integrable_log_norm_sub_complexArcsine R hR (y : ℂ)), ?_⟩
  apply (integrable_const (4 * R - Real.log (R / 2))).mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards [hμ] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hint := integrable_log_norm_sub_complexArcsine R hR (y : ℂ)
  have hmean : (∫ x, Real.log ‖x - (y : ℂ)‖ ∂complexArcsineMeasure R) = Real.log (R / 2) :=
    sub_eq_zero.mp (arcsineLogExcess_eq_zero_of_mem R hR ⟨y, hy, rfl⟩)
  calc
    _ ≤ ∫ x, 4 * R - Real.log ‖x - (y : ℂ)‖ ∂complexArcsineMeasure R := by
      apply integral_mono_ae hint.norm ((integrable_const _).sub hint)
      filter_upwards [hmass] with x hx
      change ‖Real.log ‖x - (y : ℂ)‖‖ ≤ 4 * R - Real.log ‖x - (y : ℂ)‖
      obtain ⟨a, ha, rfl⟩ := hx
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      have hdist : |a - y| ≤ 2 * R := by
        rw [abs_le]
        exact ⟨by linarith [ha.1, hy.2], by linarith [ha.2, hy.1]⟩
      have hlog : Real.log |a - y| ≤ 2 * R := by
        by_cases hzero : |a - y| = 0
        · rw [hzero, Real.log_zero]; positivity
        · have h := Real.log_le_sub_one_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero))
          linarith
      exact ⟨by linarith, by linarith⟩
    _ = _ := by rw [integral_sub (integrable_const _) hint, hmean]; simp

private theorem exteriorPoint_gt (R : ℝ) (hR : 0 < R) (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    R < (R / 2) * (s + s⁻¹) := by
  have h : 0 < (1 - s)^2 / s := div_pos (sq_pos_of_pos (sub_pos.mpr hs')) hs
  have he : (1 - s)^2 / s = s + s⁻¹ - 2 := by field_simp; ring
  rw [he] at h
  nlinarith [mul_pos hR h]

private theorem exists_rightExterior_parameter (R : ℝ) (hR : 0 < R) (z : ℝ) (hz : R < z) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (R / 2) * (s + s⁻¹) = z := by
  let a := z / R
  have ha : 1 < a := (lt_div_iff₀ hR).mpr (by simpa only [one_mul] using hz)
  let b := Real.sqrt (a ^ 2 - 1)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hbq : b ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  let s := a - b
  have hmul : s * (a + b) = 1 := by dsimp only [s]; nlinarith
  have hs : 0 < s := pos_of_mul_pos_left (by rw [hmul]; exact zero_lt_one) (by linarith)
  have hba : a - 1 < b := by
    by_contra! h
    have hz := pow_le_pow_left₀ hb h 2
    nlinarith
  have hs' : s < 1 := by dsimp only [s]; linarith
  have hadd : s⁻¹ = a + b := by
    apply mul_left_cancel₀ hs.ne'
    rw [mul_inv_cancel₀ hs.ne', hmul]
  refine ⟨s, hs, hs', ?_⟩
  rw [hadd]
  dsimp only [s, a]
  field_simp
  ring

private theorem integrable_rightExterior_log (R : ℝ) {z : ℝ} (hz : R < z)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (-R) R) :
    Integrable (fun y : ℝ => Real.log (z - y)) μ := by
  have hcont : ContinuousOn (fun y : ℝ => Real.log (z - y)) (Icc (-R) R) :=
    (continuous_const.sub continuous_id).continuousOn.log fun y hy =>
      (sub_pos.mpr (hy.2.trans_lt hz)).ne'
  have hi := hcont.integrableOn_compact (μ := μ) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hi

private theorem poisson_logPotential_identity (R : ℝ) (hR : 0 < R)
    (s : ℝ) (hs : 0 < s) (hs' : s < 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (-R) R) :
    Integrable (fun x => intervalPoissonWeight R s x * logPotential μ x) (complexArcsineMeasure R) ∧
      (∫ x, intervalPoissonWeight R s x * logPotential μ x ∂complexArcsineMeasure R) =
        Real.log s + ∫ y, Real.log ((R / 2) * (s + s⁻¹) - y) ∂μ := by
  let _ := complexArcsineMeasure_probability R hR
  have hmass : ∀ᵐ x ∂complexArcsineMeasure R, x ∈ arcsineInterval R :=
    mem_ae_iff.mpr (complexArcsineMeasure_compl_interval R)
  have hint := integrable_intervalLogKernel R hR μ hμ
  have hb := hmass.mono (fun _ hx => intervalPoissonWeight_bound R hR s hs hs' hx)
  let W := intervalPoissonWeight R s
  have hintw : Integrable (fun q : ℝ × ℂ => W q.2 * Real.log ‖q.2 - (q.1 : ℂ)‖)
      (μ.prod (complexArcsineMeasure R)) := by
    exact hint.bdd_mul ((intervalPoissonWeight_measurable R s).comp measurable_snd).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_snd.ae hb)
  have hfact (x : ℂ) : (∫ y : ℝ, W x * Real.log ‖x - (y : ℂ)‖ ∂μ) = W x * logPotential μ x := by
    rw [integral_const_mul]
    rfl
  refine ⟨hintw.integral_prod_right.congr (ae_of_all _ hfact), ?_⟩
  calc
    _ = ∫ x, ∫ y : ℝ, W x * Real.log ‖x - (y : ℂ)‖ ∂μ ∂complexArcsineMeasure R :=
      integral_congr_ae (ae_of_all _ fun x => (hfact x).symm)
    _ = ∫ y : ℝ, ∫ x, W x * Real.log ‖x - (y : ℂ)‖ ∂complexArcsineMeasure R ∂μ :=
      (integral_integral_swap (f := fun (y : ℝ) (x : ℂ) => W x * Real.log ‖x - (y : ℂ)‖) hintw).symm
    _ = ∫ y : ℝ, Real.log s + Real.log ((R / 2) * (s + s⁻¹) - y) ∂μ :=
      integral_congr_ae (hμ.mono fun y hy => arcsine_poisson_log_single_root R hR s hs hs' hy)
    _ = _ := by rw [integral_add (integrable_const _) (integrable_rightExterior_log R
        (exteriorPoint_gt R hR s hs hs') μ hμ)]; simp

/-- The exact right-exterior logarithmic tests of the projected zero measures
converge to those of the reference measure under Eq. (50). -/
theorem tendsto_integral_rightExterior_log_intervalProjectedZeroMeasure (R : ℝ) (hR : 0 < R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (-R) R)
    (hU : Continuous (logPotential μ)) (p : ℕ → Polynomial ℂ)
    (hmonic : ∀ n, (p n).Monic) (hdegree : ∀ n, (p n).natDegree = n + 1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      weightedPolynomialNormSq (complexArcsineMeasure R) (logPotential μ) (n + 1) (p n) ≤
        Real.exp (ε * (n : ℝ))) (z : ℝ) (hz : R < z) :
    Tendsto (fun n : ℕ => ∫ y, Real.log (z-y) ∂intervalProjectedZeroMeasure R
      ⟨n+1, Nat.succ_pos n⟩ (p n)) atTop (𝓝 (∫ y, Real.log (z-y) ∂μ)) := by
  obtain ⟨s, hs, hs', rfl⟩ := exists_rightExterior_parameter R hR z hz
  let _ := complexArcsineMeasure_probability R hR
  let W := intervalPoissonWeight R s
  let C := (1 - s^2)/(1-s)^2
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact div_nonneg (by nlinarith) (sq_nonneg _)
  have hmass : ∀ᵐ x ∂complexArcsineMeasure R, x ∈ arcsineInterval R :=
    mem_ae_iff.mpr (complexArcsineMeasure_compl_interval R)
  have hlim := tendsto_integral_abs_projectedPotential_sub_of_weightedNormSq R hR μ hμ hU p hmonic hdegree hbound
  have hupper (n : ℕ) :
      ‖(∫ y, Real.log ((R / 2) * (s + s⁻¹)-y) ∂intervalProjectedZeroMeasure R
          ⟨n+1, Nat.succ_pos n⟩ (p n)) - ∫ y, Real.log ((R / 2) * (s + s⁻¹)-y) ∂μ‖ ≤
        C * ∫ x, |logPotential (intervalProjectedZeroMeasure R ⟨n+1, Nat.succ_pos n⟩ (p n))
          x - logPotential μ x| ∂complexArcsineMeasure R := by
    let N : Size := ⟨n+1, Nat.succ_pos n⟩
    let ν := intervalProjectedZeroMeasure R N (p n)
    let _ := isProbabilityMeasure_intervalProjectedZeroMeasure R N (p n) (hdegree n)
    have hν := intervalProjectedZeroMeasure_ae_mem R hR N (p n)
    have hv := poisson_logPotential_identity R hR s hs hs' ν hν
    have hm := poisson_logPotential_identity R hR s hs hs' μ hμ
    have hvi : Integrable (logPotential ν) (complexArcsineMeasure R) :=
      (integrable_intervalLogKernel R hR ν hν).integral_prod_right
    have hmi : Integrable (logPotential μ) (complexArcsineMeasure R) :=
      (integrable_intervalLogKernel R hR μ hμ).integral_prod_right
    have hsub : Integrable (fun x => W x * (logPotential ν x - logPotential μ x))
        (complexArcsineMeasure R) := by
      rw [show (fun x => W x * (logPotential ν x - logPotential μ x)) =
          (fun x => W x * logPotential ν x) - (fun x => W x * logPotential μ x) by
        funext x
        exact mul_sub _ _ _]
      exact hv.1.sub hm.1
    have he :
        (∫ y, Real.log ((R / 2) * (s + s⁻¹)-y) ∂ν) - ∫ y, Real.log ((R / 2) * (s + s⁻¹)-y) ∂μ =
          ∫ x, W x * (logPotential ν x - logPotential μ x) ∂complexArcsineMeasure R := by
      simp_rw [mul_sub]
      rw [integral_sub hv.1 hm.1, hv.2, hm.2]
      ring
    change ‖(∫ y, Real.log ((R / 2) * (s + s⁻¹)-y) ∂ν) -
      ∫ y, Real.log ((R / 2) * (s + s⁻¹)-y) ∂μ‖ ≤ _
    rw [he]
    calc
      _ ≤ ∫ x, ‖W x * (logPotential ν x - logPotential μ x)‖ ∂complexArcsineMeasure R :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, C * |logPotential ν x - logPotential μ x| ∂complexArcsineMeasure R := by
        apply integral_mono_ae hsub.norm ((hvi.sub hmi).abs.const_mul C)
        filter_upwards [hmass] with x hx
        rw [norm_mul, Real.norm_eq_abs (logPotential ν x - logPotential μ x)]
        exact mul_le_mul_of_nonneg_right (intervalPoissonWeight_bound R hR s hs hs' hx) (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hconst : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
  have ht := hconst.mul hlim
  simp only [mul_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) hupper ht

end HeatFlow
