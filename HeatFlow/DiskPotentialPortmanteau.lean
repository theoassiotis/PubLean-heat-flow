module

public import HeatFlow.DiskLogPotential
public import HeatFlow.WeakConvergence
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Tactic.Linarith

/-! Bounded-below continuous disk potentials under actual weak convergence.
The conclusion is expressed by all eventual lower bounds, so it also covers
sequences of integrals tending to positive infinity without a real-liminf convention. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace HeatFlow

/-- Portmanteau lower bound for an integrable continuous test with a global lower bound. -/
theorem Weakly.eventually_integral_continuous_bddBelow_ge
    {ι : Type*} {l : Filter ι} {μi : ι → Measure ℂ} {μ : Measure ℂ}
    (hw : Weakly l μi μ) (hprob : ∀ i, IsProbabilityMeasure (μi i)) [IsProbabilityMeasure μ]
    (g : ℂ → ℝ) (hg : Continuous g) (B : ℝ) (hB : ∀ z, B ≤ g z)
    (hgi : ∀ i, Integrable g (μi i)) (hgμ : Integrable g μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, (∫ z, g z ∂μ) - ε ≤ ∫ z, g z ∂μi i := by
  let h : ℂ → ℝ := fun z => g z - B
  have hh : Continuous h := hg.sub continuous_const
  have hnonneg : ∀ z, 0 ≤ h z := fun z => sub_nonneg.mpr (hB z)
  have hiμ : Integrable h μ := hgμ.sub (integrable_const _)
  let fk : ℕ → BoundedContinuousFunction ℂ ℝ := fun k =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z => min (h z) (k : ℝ))
      (hh.min continuous_const) (k : ℝ) (fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnonneg z) (Nat.cast_nonneg k))]
        exact min_le_right _ _)
  have hlim (z : ℂ) : Tendsto (fun k : ℕ => fk k z) atTop (𝓝 (h z)) := by
    have he : ∀ᶠ k : ℕ in atTop, h z ≤ (k : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (h z))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with k hk
    exact (min_eq_left hk).symm
  have hlimint : Tendsto (fun k : ℕ => ∫ z, fk k z ∂μ) atTop (𝓝 (∫ z, h z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence h
      (fun k => (fk k).continuous.aestronglyMeasurable) hiμ _ (ae_of_all _ hlim)
    intro k
    exact ae_of_all _ (fun z => by
      change ‖min (h z) (k : ℝ)‖ ≤ h z
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnonneg z) (Nat.cast_nonneg k))]
      exact min_le_left _ _)
  obtain ⟨k, hk⟩ := (hlimint.eventually (lt_mem_nhds (show
    (∫ z, h z ∂μ) - ε / 2 < ∫ z, h z ∂μ by linarith))).exists
  have hweak := (hw (fk k)).eventually (lt_mem_nhds (show
      (∫ z, fk k z ∂μ) - ε / 2 < ∫ z, fk k z ∂μ by linarith))
  filter_upwards [hweak] with i hi
  have : IsProbabilityMeasure (μi i) := hprob i
  have hiInt : Integrable h (μi i) := (hgi i).sub (integrable_const _)
  have hmono : (∫ z, fk k z ∂μi i) ≤ ∫ z, h z ∂μi i :=
    integral_mono ((fk k).integrable (μ := μi i)) hiInt (fun z => min_le_left _ _)
  have hμeq : (∫ z, h z ∂μ) = (∫ z, g z ∂μ) - B := by
    change (∫ z, g z - B ∂μ) = _
    rw [integral_sub hgμ (integrable_const _), integral_const]
    simp
  have hieq : (∫ z, h z ∂μi i) = (∫ z, g z ∂μi i) - B := by
    change (∫ z, g z - B ∂μi i) = _
    rw [integral_sub (hgi i) (integrable_const _), integral_const]
    simp
  rw [hμeq] at hk
  rw [hieq] at hmono
  linarith

/-- The same Portmanteau statement as a literal extended-real liminf inequality. -/
theorem Weakly.integral_continuous_bddBelow_le_liminf
    {ι : Type*} {l : Filter ι} {μi : ι → Measure ℂ} {μ : Measure ℂ}
    (hw : Weakly l μi μ) (hprob : ∀ i, IsProbabilityMeasure (μi i)) [IsProbabilityMeasure μ]
    (g : ℂ → ℝ) (hg : Continuous g) (B : ℝ) (hB : ∀ z, B ≤ g z)
    (hgi : ∀ i, Integrable g (μi i)) (hgμ : Integrable g μ) :
    (((∫ z, g z ∂μ) : ℝ) : EReal) ≤ Filter.liminf (fun i => (((∫ z, g z ∂μi i) : ℝ) : EReal)) l := by
  have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ => (((∫ z, g z ∂μ) - (((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : EReal))
      atTop (𝓝 (((∫ z, g z ∂μ) : ℝ) : EReal)) := by
    change Tendsto (((↑) : ℝ → EReal) ∘
      (fun n : ℕ => (∫ z, g z ∂μ) - (((n + 1 : ℕ) : ℝ))⁻¹)) atTop _
    simpa only [sub_zero] using continuous_coe_real_ereal.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub hinv)
  apply le_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro n
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [hw.eventually_integral_continuous_bddBelow_ge hprob g hg B hB hgi hgμ
    ((((n + 1 : ℕ) : ℝ))⁻¹) (by positivity)] with i hi
  exact EReal.coe_le_coe_iff.mpr hi

/-- Every real-valued test is integrable against the finite empirical zero measure. -/
theorem integrable_real_zeroMeasure (N : Size) (p : Polynomial ℂ) (f : ℂ → ℝ) :
    Integrable f (zeroMeasure N p) := by
  have hs (s : Multiset ℂ) : Integrable f (s.map (fun w => Measure.dirac w)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, integrable_add_measure]
      exact ⟨integrable_dirac (by simp), ih⟩
  have hN : ((N : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast N.pos.ne'
  exact (hs p.roots).smul_measure (ENNReal.inv_ne_top.mpr hN)

private theorem integrable_continuous_compact_support_measure
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    (g : ℂ → ℝ) (hg : Continuous g) : Integrable g μ := by
  have hh := hg.continuousOn.integrableOn_compact (μ := μ) hμ
  have hsupp : ∀ᵐ z ∂μ, z ∈ μ.support := μ.support_mem_ae
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at hh

/-- Disk-averaged root potentials obey Portmanteau under the actual initial empirical law.
No convergence of singular point potentials is assumed. -/
theorem Weakly.integral_diskLogPotential_le_liminf_zeroMeasure
    {ι : Type*} {l : Filter ι} (N : ι → Size) (p : ι → Polynomial ℂ)
    (hdegree : ∀ i, (p i).natDegree = (N i : ℕ))
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (hw : Weakly l (fun i => zeroMeasure (N i) (p i)) μ)
    (b : ℂ) (R : ℝ) (hR : 0 < R) :
    (((∫ w, diskLogPotential R (w - b) ∂μ) : ℝ) : EReal) ≤
      Filter.liminf (fun i => (((∫ w, diskLogPotential R (w - b) ∂zeroMeasure (N i) (p i)) : ℝ) : EReal)) l := by
  have hg : Continuous (fun w : ℂ => diskLogPotential R (w - b)) :=
    (continuous_diskLogPotential R hR).comp (continuous_id.sub continuous_const)
  exact hw.integral_continuous_bddBelow_le_liminf
    (fun i => isProbabilityMeasure_zeroMeasure (N i) (p i) (hdegree i))
    (fun w => diskLogPotential R (w - b)) hg (Real.log R - 1 / 2)
    (fun w => diskLogPotential_ge R hR (w - b))
    (fun i => integrable_real_zeroMeasure (N i) (p i) _)
    (integrable_continuous_compact_support_measure μ hμ _ hg)

end HeatFlow
