module

public import HeatFlow.EllipticMeasure
public import HeatFlow.DiskLogPotential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The actual ellipse logarithmic potential, its pole integrability and continuity,
and the exact circular formula. The source uses the positive-logarithm convention. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace HeatFlow

/-- The actual logarithmic potential of the planar ellipse measure. -/
def ellipticLogPotential (S : ℝ) (c z : ℂ) : ℝ :=
  ∫ w, Real.log ‖z-w‖ ∂ellipticMeasure S c

private theorem integrable_planar_log_of_compact_density
    (μ : Measure ℂ) (hK : IsCompact μ.support) (C : ℝ)
    (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℂ)) (z : ℂ) :
    Integrable (fun w => Real.log ‖z-w‖) μ := by
  have hv : IntegrableOn (fun w => Real.log ‖z-w‖) μ.support volume := by
    have h := (locallyIntegrable_log_norm_sub_complex z).integrableOn_isCompact hK
    simpa only [norm_sub_rev] using h
  have hd : μ.restrict μ.support ≤ ENNReal.ofReal C • volume.restrict μ.support := by
    simpa only [Measure.restrict_smul] using Measure.restrict_mono_measure hμ μ.support
  have hi := hv.of_measure_le_smul ENNReal.ofReal_ne_top hd
  have hsupp : ∀ᵐ w ∂μ, w ∈ μ.support := μ.support_mem_ae
  rwa [Measure.restrict_eq_self_of_ae_mem hsupp] at hi

theorem integrable_log_ellipticMeasure (S : ℝ) (c : ℂ) (z : ℂ) :
    Integrable (fun w => Real.log ‖z-w‖) (ellipticMeasure S c) := by
  apply integrable_planar_log_of_compact_density (ellipticMeasure S c)
    (isCompact_support_ellipticMeasure S c) (S / (Real.pi * (S^2-‖c‖^2)))
  change ENNReal.ofReal (S / (Real.pi * (S^2-‖c‖^2))) • volume.restrict (ellipse S c) ≤ _
  intro A
  simp only [smul_apply]
  gcongr
  exact Measure.restrict_le_self

@[simp] theorem ellipticMeasure_one_zero_eq_uniformClosedDisk :
    ellipticMeasure 1 0 = uniformClosedDisk := by
  have he : ellipseCLM 1 0 = ContinuousLinearMap.id ℝ ℂ := by
    ext z
    simp [ellipseCLM_apply]
  have h := uniformClosedDisk_map_ellipseCLM 1 0 zero_lt_one (by simp)
  rw [he] at h
  change uniformClosedDisk.map id = ellipticMeasure 1 0 at h
  rw [Measure.map_id] at h
  exact h.symm

private theorem complex_closedBall_ae_eq_ball (z : ℂ) (R : ℝ) :
    closedBall z R =ᵐ[volume] ball z R := by
  apply (ae_eq_of_subset_of_measure_ge ball_subset_closedBall _
    measurableSet_ball.nullMeasurableSet (isCompact_closedBall z R).measure_lt_top.ne).symm
  rw [Measure.addHaar_closedBall_eq_addHaar_ball]

/-- The actual circular probability potential agrees with the checked disk average. -/
theorem ellipticLogPotential_one_zero_eq_disk (z : ℂ) :
    ellipticLogPotential 1 0 z = diskLogPotential 1 z := by
  rw [ellipticLogPotential, ellipticMeasure_one_zero_eq_uniformClosedDisk,
    uniformClosedDisk, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le)]
  rw [Measure.restrict_congr_set (complex_closedBall_ae_eq_ball 0 1)]
  simp only [smul_eq_mul, diskLogPotential, one_pow, mul_one]
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro w _
  change Real.log ‖z-w‖ = Real.log ‖w-z‖
  rw [norm_sub_rev]

/-- Lemma 3.4's exact unit-disk formula, including the boundary. -/
theorem ellipticLogPotential_one_zero_eq (z : ℂ) :
    ellipticLogPotential 1 0 z =
      if ‖z‖ ≤ 1 then (‖z‖^2-1)/2 else Real.log ‖z‖ := by
  rw [ellipticLogPotential_one_zero_eq_disk, diskLogPotential_eq 1 zero_lt_one]
  split_ifs
  · simp only [Real.log_one, one_pow, mul_one]
    ring
  · rfl

private def planarLogTail (n : ℕ) (w : ℂ) : ℝ :=
  (ball (0 : ℂ) (Real.exp (-(n : ℝ)))).indicator (fun w => |Real.log ‖w‖|) w

private theorem planarLogTail_nonneg (n : ℕ) (w : ℂ) : 0 ≤ planarLogTail n w :=
  Set.indicator_nonneg (fun _ _ => abs_nonneg _) w

private theorem integrable_planarLogTail (n : ℕ) : Integrable (planarLogTail n) volume := by
  have h : IntegrableOn (fun w : ℂ => |Real.log ‖w‖|) (closedBall 0 (Real.exp (-(n : ℝ)))) volume := by
    change Integrable (fun w : ℂ => |Real.log ‖w‖|) (volume.restrict (closedBall 0 (Real.exp (-(n : ℝ)))))
    simpa only [Real.norm_eq_abs] using
      (locallyIntegrable_log_norm_complex.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) (Real.exp (-(n : ℝ))))).norm
  exact (h.mono_set ball_subset_closedBall).integrable_indicator measurableSet_ball

private theorem planarLogTail_le_zero (n : ℕ) (w : ℂ) : planarLogTail n w ≤ planarLogTail 0 w := by
  have hr : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
  by_cases hw : w ∈ ball (0 : ℂ) (Real.exp (-(n : ℝ)))
  · have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr hw
    simp only [planarLogTail, Nat.cast_zero, neg_zero, Real.exp_zero,
      Set.indicator_of_mem hw, Set.indicator_of_mem hw1]
    exact le_rfl
  · rw [planarLogTail, Set.indicator_of_notMem hw]
    exact planarLogTail_nonneg 0 w

private theorem tendsto_integral_planarLogTail :
    Tendsto (fun n => ∫ w, planarLogTail n w) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hpoint (w : ℂ) : Tendsto (fun n => planarLogTail n w) atTop (𝓝 0) := by
    by_cases hw : w = 0
    · subst w
      have he : (fun n => planarLogTail n 0) = (fun _ : ℕ => (0 : ℝ)) := by
        funext n
        by_cases hm : (0 : ℂ) ∈ ball 0 (Real.exp (-(n : ℝ))) <;> simp [planarLogTail, hm]
      rw [he]
      exact tendsto_const_nhds
    · apply tendsto_const_nhds.congr'
      filter_upwards [hr.eventually (gt_mem_nhds (norm_pos_iff.mpr hw))] with n hn
      have hm : w ∉ ball (0 : ℂ) (Real.exp (-(n : ℝ))) := by
        simp only [mem_ball, dist_zero_right]
        exact not_lt_of_ge hn.le
      simp only [planarLogTail, Set.indicator_of_notMem hm]
  have h := tendsto_integral_of_dominated_convergence (planarLogTail 0)
    (fun n => (integrable_planarLogTail n).aestronglyMeasurable)
    (integrable_planarLogTail 0)
    (fun n => ae_of_all _ (fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (planarLogTail_nonneg n w)]
      exact planarLogTail_le_zero n w))
    (ae_of_all _ hpoint)
  simpa only [integral_zero] using h

private def planarRegularizedLogKernel (n : ℕ) (z w : ℂ) : ℝ :=
  Real.log (max ‖z-w‖ (Real.exp (-(n : ℝ))))

private theorem continuous_planarRegularizedLogKernel (n : ℕ) :
    Continuous (fun p : ℂ × ℂ => planarRegularizedLogKernel n p.1 p.2) := by
  apply Continuous.log
  · fun_prop [planarRegularizedLogKernel]
  · intro p
    exact ne_of_gt ((Real.exp_pos _).trans_le (le_max_right _ _))

private theorem integrable_planarRegularizedLogKernel (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) (n : ℕ) (z : ℂ) :
    Integrable (planarRegularizedLogKernel n z) μ := by
  have hc : Continuous (planarRegularizedLogKernel n z) := (continuous_planarRegularizedLogKernel n).comp (continuous_const.prodMk continuous_id)
  have h := hc.continuousOn.integrableOn_compact (μ := μ) hK
  have hsupp : ∀ᵐ w ∂μ, w ∈ μ.support := μ.support_mem_ae
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at h

private theorem continuous_integral_planarRegularizedLogKernel (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) (n : ℕ) :
    Continuous (fun z => ∫ w, planarRegularizedLogKernel n z w ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro z₀
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ 1).prod hK).exists_bound_of_continuousOn
    (continuous_planarRegularizedLogKernel n).continuousOn
  have hsupp : ∀ᵐ w ∂μ, w ∈ μ.support := μ.support_mem_ae
  apply continuousAt_of_dominated (bound := fun _ => M)
  · exact Eventually.of_forall fun z =>
      ((continuous_planarRegularizedLogKernel n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds z₀ zero_lt_one] with z hz
    exact hsupp.mono fun w hw => hM (z,w) ⟨hz,hw⟩
  · exact integrable_const M
  · exact ae_of_all _ fun w =>
      ((continuous_planarRegularizedLogKernel n).comp (continuous_id.prodMk continuous_const)).continuousAt

private theorem abs_planarRegularizedLogKernel_sub_le_tail (n : ℕ) (z w : ℂ)
    (hne : z-w ≠ 0) :
    |planarRegularizedLogKernel n z w - Real.log ‖z-w‖| ≤ planarLogTail n (z-w) := by
  have hd : 0 < ‖z-w‖ := norm_pos_iff.mpr hne
  by_cases hsmall : ‖z-w‖ < Real.exp (-(n : ℝ))
  · have hm : z-w ∈ ball (0 : ℂ) (Real.exp (-(n : ℝ))) := by
      simpa only [mem_ball, dist_zero_right] using hsmall
    have hl : Real.log ‖z-w‖ ≤ -(n : ℝ) := by
      simpa only [Real.log_exp] using Real.log_le_log hd hsmall.le
    have hn : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
    rw [planarRegularizedLogKernel, max_eq_right hsmall.le, Real.log_exp,
      planarLogTail, Set.indicator_of_mem hm, abs_of_nonneg (sub_nonneg.mpr hl),
      abs_of_nonpos (hl.trans hn)]
    linarith
  · have hm : z-w ∉ ball (0 : ℂ) (Real.exp (-(n : ℝ))) := by
      simpa only [mem_ball, dist_zero_right] using hsmall
    rw [planarRegularizedLogKernel, max_eq_left (le_of_not_gt hsmall), sub_self, abs_zero,
      planarLogTail, Set.indicator_of_notMem hm]

private theorem planar_regularization_error (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hK : IsCompact μ.support) (C : ℝ) (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℂ)) (n : ℕ) (z : ℂ) :
    |(∫ w, planarRegularizedLogKernel n z w ∂μ) - (∫ w, Real.log ‖z-w‖ ∂μ)| ≤
      C * (∫ w, planarLogTail n w) := by
  have htvol : Integrable (fun w => planarLogTail n (z-w)) volume :=
    (integrable_planarLogTail n).comp_sub_left z
  have ht : Integrable (fun w => planarLogTail n (z-w)) μ :=
    htvol.of_measure_le_smul ENNReal.ofReal_ne_top hμ
  have hreg := integrable_planarRegularizedLogKernel μ hK n z
  have hlog := integrable_planar_log_of_compact_density μ hK C hμ z
  have hnull : μ {z} = 0 := by
    apply le_antisymm _ bot_le
    exact (hμ {z}).trans_eq (by simp)
  have hne : ∀ᵐ w ∂μ, z-w ≠ 0 := by
    have hh : ∀ᵐ w ∂μ, w ≠ z := ae_iff.mpr (by simpa using hnull)
    filter_upwards [hh] with w hw
    exact fun h => hw (sub_eq_zero.mp h).symm
  rw [← integral_sub hreg hlog]
  calc
    _ ≤ ∫ w, |planarRegularizedLogKernel n z w - Real.log ‖z-w‖| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun w => planarRegularizedLogKernel n z w - Real.log ‖z-w‖)
    _ ≤ ∫ w, planarLogTail n (z-w) ∂μ := by
      apply integral_mono_ae
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hreg.sub hlog).norm) ht
      exact hne.mono (fun w hw => abs_planarRegularizedLogKernel_sub_le_tail n z w hw)
    _ ≤ ∫ w, planarLogTail n (z-w) ∂(ENNReal.ofReal C • volume) :=
      integral_mono_measure hμ (ae_of_all _ (fun w => planarLogTail_nonneg n (z-w)))
        (htvol.smul_measure ENNReal.ofReal_ne_top)
    _ = _ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul,
        integral_sub_left_eq_self (planarLogTail n) volume z]

/-- A compactly supported planar measure with bounded Lebesgue density has a
continuous actual logarithmic potential, including at every point of its support. -/
theorem continuous_planar_log_potential_of_compact_density
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hK : IsCompact μ.support)
    (C : ℝ) (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℂ)) :
    Continuous (fun z => ∫ w, Real.log ‖z-w‖ ∂μ) := by
  have huni : TendstoUniformly (fun n z => ∫ w, planarRegularizedLogKernel n z w ∂μ)
      (fun z => ∫ w, Real.log ‖z-w‖ ∂μ) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hlim := tendsto_integral_planarLogTail.const_mul C
    have hlim' : Tendsto (fun n => C * ∫ w, planarLogTail n w) atTop (𝓝 0) := by simpa using hlim
    filter_upwards [hlim'.eventually (gt_mem_nhds hε)] with n hn z
    rw [Real.dist_eq, abs_sub_comm]
    exact (planar_regularization_error μ hK C hC hμ n z).trans_lt hn
  exact huni.continuous (Eventually.of_forall (fun n =>
    continuous_integral_planarRegularizedLogKernel μ hK n)).frequently

/-- The actual ellipse potential is continuous throughout the plane on its strict
nondegenerate domain. In particular this proves the continuity assertion for U_c. -/
theorem continuous_ellipticLogPotential (S : ℝ) (c : ℂ) (hS : 0 < S) (hc : ‖c‖ < S) :
    Continuous (ellipticLogPotential S c) := by
  let _ : IsProbabilityMeasure (ellipticMeasure S c) := ellipticMeasure_probability S c hS hc
  apply continuous_planar_log_potential_of_compact_density (ellipticMeasure S c)
    (isCompact_support_ellipticMeasure S c) (S / (Real.pi * (S^2-‖c‖^2)))
  · apply div_nonneg hS.le
    exact mul_nonneg Real.pi_pos.le (by nlinarith [norm_nonneg c])
  · change ENNReal.ofReal (S / (Real.pi * (S^2-‖c‖^2))) • volume.restrict (ellipse S c) ≤ _
    intro A
    simp only [smul_apply]
    gcongr
    exact Measure.restrict_le_self

theorem continuous_unit_ellipticLogPotential (c : ℂ) (hc : ‖c‖ < 1) :
    Continuous (ellipticLogPotential 1 c) := continuous_ellipticLogPotential 1 c zero_lt_one hc

end HeatFlow
