module

public import HeatFlow.WeakConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology BoundedContinuousFunction Uniformity

namespace HeatFlow

private theorem eventually_small_test_displacement
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)] {K : Set X}
    (hK : IsCompact K) {q : X → X} (hq : Continuous q) (hqK : ∀ x, q x ∈ K)
    (hnear : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => ν n {x | δ ≤ dist x (q x)}) atTop (𝓝 0))
    (f : X →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x - f (q x) ∂ν n) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun _ => ha.trans_le (norm_nonneg _)), ?_⟩
  intro ε hε
  have hu : {p : ℝ × ℝ | dist p.1 p.2 < ε / 2} ∈ 𝓤 ℝ :=
    Metric.dist_mem_uniformity (div_pos hε (by norm_num))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformity_basis_dist.mem_iff.mp
    (hK.uniformContinuousAt_of_continuousAt f
      (fun _ _ => f.continuous.continuousAt) hu)
  let S : Set X := {x | δ ≤ dist x (q x)}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const (continuous_id.dist hq)).measurableSet
  have hreal : Tendsto (fun n => (ν n).real S) atTop (𝓝 0) := by
    exact (ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top (ν n) S)).mpr (hnear δ hδ)
  have ht : Tendsto (fun n => ε / 2 + 2 * ‖f‖ * (ν n).real S) atTop (𝓝 (ε / 2)) := by
    simpa only [mul_zero, add_zero] using (hreal.const_mul (2 * ‖f‖)).const_add (ε / 2)
  have hlarge : ∀ᶠ n in atTop, ε / 2 + 2 * ‖f‖ * (ν n).real S < ε :=
    ht.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hlarge] with n hn
  have hf : Integrable (fun x => f x - f (q x)) (ν n) :=
    (f.integrable (μ := ν n)).sub ((f.compContinuous ⟨q, hq⟩).integrable (μ := ν n))
  have hb (x : X) : ‖f x - f (q x)‖ ≤ ε / 2 + S.indicator (fun _ => 2 * ‖f‖) x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      calc
        _ ≤ ‖f x‖ + ‖f (q x)‖ := norm_sub_le _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        _ ≤ _ := by linarith
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hxδ : dist x (q x) < δ := lt_of_not_ge hx
      have hm : (q x, x) ∈ {p : X × X | dist p.1 p.2 < δ} := by
        simpa only [mem_ofPred_eq, dist_comm] using hxδ
      have hclose : dist (f (q x)) (f x) < ε / 2 := hd hm (hqK x)
      rw [dist_eq_norm, norm_sub_rev] at hclose
      exact hclose.le
  apply lt_of_le_of_lt _ hn
  calc
    _ ≤ ∫ x, ‖f x - f (q x)‖ ∂ν n := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ε / 2 + S.indicator (fun _ => 2 * ‖f‖) x ∂ν n :=
      integral_mono hf.norm ((integrable_const _).add ((integrable_const _).indicator hS)) hb
    _ = _ := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hS),
        integral_const, integral_indicator_const _ hS]
      simp [smul_eq_mul, mul_comm]

/-- A weak limit of projected probabilities is also the original weak limit
when projection lands in a compact set and the displaced mass vanishes. -/
theorem weakly_of_map_of_vanishing_displacement
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)] {μ : Measure X} {K : Set X}
    (hK : IsCompact K) {q : X → X} (hq : Continuous q) (hqK : ∀ x, q x ∈ K)
    (hnear : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => ν n {x | δ ≤ dist x (q x)}) atTop (𝓝 0))
    (hw : Weakly atTop (fun n => (ν n).map q) μ) :
    Weakly atTop ν μ := by
  intro f
  have hdiff := eventually_small_test_displacement hK hq hqK hnear f
  have hmap := hw f
  simp_rw [integral_map hq.measurable.aemeasurable f.continuous.aestronglyMeasurable] at hmap
  have hi (n : ℕ) : (∫ x, f (q x) ∂ν n) + (∫ x, f x - f (q x) ∂ν n) =
      ∫ x, f x ∂ν n := by
    have hqf : Integrable (fun x => f (q x)) (ν n) :=
      (f.compContinuous ⟨q, hq⟩).integrable (μ := ν n)
    rw [integral_sub (f.integrable (μ := ν n)) hqf]
    ring
  have h := hmap.add hdiff
  change Tendsto (fun n => (∫ x, f (q x) ∂ν n) + (∫ x, f x - f (q x) ∂ν n))
    atTop (𝓝 ((∫ x, f x ∂μ) + 0)) at h
  simpa only [hi, add_zero] using h

end HeatFlow
