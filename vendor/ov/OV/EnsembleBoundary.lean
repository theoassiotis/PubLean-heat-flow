module

public import OV.EnsembleApplications

/-! # Inverse-Laguerre boundary-law support and the trace-identity reduction -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology

namespace OV.Ensembles

/-- The positive Laguerre–Polya boundary restrictions of Remark 2.7. -/
def PositiveBoundary (ω : Parameters) : Prop :=
  ω.neg = 0 ∧ Summable ω.pos ∧ (∑' i, ω.pos i) ≤ ω.gamma1 ∧ ω.gamma2 = 0

theorem positiveBoundary_iff_partialSums (ω : Parameters) :
    PositiveBoundary ω ↔ ω.neg = 0 ∧
      (∀ n, (∑ i ∈ range n, ω.pos i) ≤ ω.gamma1) ∧ ω.gamma2 = 0 := by
  constructor
  · rintro ⟨hn, hs, ht, hγ⟩
    exact ⟨hn, fun n => (hs.sum_le_tsum (range n) (fun i _ => ω.pos_nonneg i)).trans ht, hγ⟩
  · rintro ⟨hn, hp, hγ⟩
    have hs : Summable ω.pos := summable_of_sum_range_le ω.pos_nonneg hp
    exact ⟨hn, hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (.of_forall hp), hγ⟩

/-- Countably many finite-coordinate tests make the support condition Borel,
including summability; no measurability of an arbitrary event is assumed. -/
theorem measurableSet_positiveBoundary : MeasurableSet {ω : Parameters | PositiveBoundary ω} := by
  simp_rw [positiveBoundary_iff_partialSums]
  have hn : MeasurableSet {ω : Parameters | ω.neg = 0} := by
    have he : {ω : Parameters | ω.neg = 0} =
        ⋂ i : ℕ, {ω : Parameters | ω.neg i = 0} := by ext ω; simp [funext_iff]
    rw [he]
    exact MeasurableSet.iInter (fun i => measurableSet_eq_fun
      (Parameters.continuous_neg i).measurable measurable_const)
  have hp : MeasurableSet {ω : Parameters | ∀ n, (∑ i ∈ range n, ω.pos i) ≤ ω.gamma1} := by
    simpa only [ofPred_forall] using MeasurableSet.iInter (fun n : ℕ =>
      measurableSet_le
        (Finset.measurable_sum _ (fun i _ => (Parameters.continuous_pos i).measurable))
        Parameters.continuous_gamma1.measurable)
  exact hn.inter (hp.inter (measurableSet_eq_fun Parameters.measurable_gamma2 measurable_const))

namespace CoherentDensityFamily

/-- Any coherent family with a.s. nonnegative rows has a boundary measure
supported on the positive LP parameters. The proof only uses AN's boundary
limit and the proved deterministic Remark 2.7. -/
theorem boundary_positive_of_rows {θ : ℝ} {hθ : 0 < θ}
    {raw : (N : ℕ) → Measure (Tuple N)} (D : CoherentDensityFamily θ hθ raw)
    (B : Orbital.BoundaryTheorems θ hθ)
    (hp : ∀ N, ∀ᵐ x ∂(D.rows N : Measure (Tuple N)), ∀ i, 0 ≤ x.x i) :
    ∀ᵐ ω ∂(D.boundaryLaw B : Measure Parameters), PositiveBoundary ω := by
  obtain ⟨ω, hω, hlaw, hov⟩ := B.exists_boundary D.arrayLaw D.coherent
  have hrows : ∀ᵐ a ∂(D.arrayLaw : Measure InterlacingArray), ∀ N i, 0 ≤ (a.row N).x i := by
    apply ae_all_iff.mpr
    intro N
    have hn := hp N
    rw [← D.rowLaw N] at hn
    exact (Measure.tendsto_ae_map (InterlacingArray.measurable_row N).aemeasurable).eventually hn
  have ha : ∀ᵐ a ∂(D.arrayLaw : Measure InterlacingArray), PositiveBoundary (ω a) := by
    filter_upwards [hov, hrows] with a ha hpos
    exact ha.positive_parameters (fun N i => div_nonneg (hpos N i) (Nat.cast_nonneg N))
  have hm := (ae_map_iff hω.aemeasurable measurableSet_positiveBoundary).mpr ha
  change ∀ᵐ p ∂(D.arrayLaw.map ω : Measure Parameters), PositiveBoundary p at hm
  rwa [hlaw] at hm

end CoherentDensityFamily

/-- The positivity conclusions hold under the boundary measure nu_IL itself,
not only for a chosen version of the random boundary map. -/
theorem inverseLaguerre_boundary_support {β : ℝ} {hβ : 0 < β} {η : ILParameter}
    (D : InverseLaguerreInput β hβ η)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num))) :
    ∀ᵐ ω ∂(D.boundaryLaw B : Measure Parameters), PositiveBoundary ω := by
  apply D.boundary_positive_of_rows B
  intro N
  filter_upwards [inverseLaguerreRows_ae_positive D N] with x hx i
  exact (hx i).le

/-- The entire-function formula before the external trace identity is used. -/
theorem inverseLaguerre_boundary_ordinaryProduct {β : ℝ} {hβ : 0 < β} {η : ILParameter}
    (D : InverseLaguerreInput β hβ η)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num))) :
    ∀ᵐ ω ∂(D.boundaryLaw B : Measure Parameters), ∀ z : ℂ,
      E ω z = Complex.exp (((-ω.gamma1 + ∑' i, ω.pos i : ℝ) : ℂ) * z) *
        (∏' i, (1 - z * (ω.pos i : ℂ))) := by
  filter_upwards [inverseLaguerre_boundary_support D B] with ω hω
  exact E_eq_ordinaryProduct ω hω.1 hω.2.2.2 hω.2.1

/-- Use of the external inverse-Laguerre trace
identity: it removes the residual exponential, without any further assumptions
on roots or multiplicities. This theorem does not assert that AN proves htrace. -/
theorem inverseLaguerre_boundary_pureProduct {β : ℝ} {hβ : 0 < β} {η : ILParameter}
    (D : InverseLaguerreInput β hβ η)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num)))
    (htrace : ∀ᵐ ω ∂(D.boundaryLaw B : Measure Parameters), ω.gamma1 = ∑' i, ω.pos i) :
    ∀ᵐ ω ∂(D.boundaryLaw B : Measure Parameters), ∀ z : ℂ,
      E ω z = ∏' i, (1 - z * (ω.pos i : ℂ)) := by
  filter_upwards [inverseLaguerre_boundary_ordinaryProduct D B, htrace] with ω he ht
  intro z
  simpa only [ht, neg_add_cancel, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul] using he z

end OV.Ensembles
