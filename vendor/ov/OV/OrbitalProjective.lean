module

public import OV.RowCoordinates
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-!
# Kolmogorov extension of coherent orbital row laws

Finite-subset laws are obtained from the finite orbital distribution at the
maximum selected level. Their projectivity is proved from finite-law consistency.
The resulting raw product law has the exact finite orbital restrictions and
is almost surely interlacing.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace OV.Orbital

/-- Joint law of an arbitrary finite subset of row indices. -/
noncomputable def subsetLaw (θ : ℝ) (hθ : 0 < θ)
    (μ : (N : ℕ) → ProbabilityMeasure (Tuple N)) (S : Finset ℕ) : Measure ((i : S) → Tuple i) :=
  (finiteLaw θ hθ (S.sup id) (μ (S.sup id))).map
    (Rows.select (S.sup id) S (fun _ hi => Finset.le_sup (f := id) hi))

instance subsetLaw_isProbabilityMeasure (θ : ℝ) (hθ : 0 < θ)
    (μ : (N : ℕ) → ProbabilityMeasure (Tuple N)) (S : Finset ℕ) :
    IsProbabilityMeasure (subsetLaw θ hθ μ S) := by
  unfold subsetLaw
  infer_instance

/-- Any containing level gives the same finite-subset marginal. -/
theorem CoherentRows.subsetLaw_at_level {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ)
    (S : Finset ℕ) (N : ℕ) (hS : ∀ i ∈ S, i ≤ N) :
    subsetLaw θ hθ μ S = (finiteLaw θ hθ N (μ N)).map (Rows.select N S hS) := by
  have hm : S.sup id ≤ N := Finset.sup_le hS
  rw [subsetLaw, ← hc.finiteLaw_restrict hm,
    Measure.map_map (Rows.measurable_select _ _ _) (Rows.measurable_restrict hm),
    Rows.select_restrict]

/-- The specialised finite-dimensional laws satisfy Mathlib's projectivity condition. -/
theorem CoherentRows.projective {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) :
    IsProjectiveMeasureFamily (subsetLaw θ hθ μ) := by
  intro I J hJI
  have hm : Measurable (Finset.restrict₂ hJI : ((i : I) → Tuple i) → (j : J) → Tuple j) :=
    Measurable.of_eval (fun j : J => measurable_pi_apply (⟨j.val, hJI j.property⟩ : I))
  rw [hc.subsetLaw_at_level J (I.sup id) (fun _ hi => Finset.le_sup (f := id) (hJI hi)), subsetLaw,
    Measure.map_map hm (Rows.measurable_select _ _ _)]
  rfl

/-- The raw product-space law supplied by Kolmogorov extension. -/
noncomputable def rawArrayLaw {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) : Measure RawRows :=
  projectiveLimit (subsetLaw θ hθ μ) hc.projective

instance rawArrayLaw_isProbabilityMeasure {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) :
    IsProbabilityMeasure (rawArrayLaw hc) := by
  unfold rawArrayLaw
  infer_instance

theorem rawArrayLaw_projectiveLimit {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) :
    IsProjectiveLimit (rawArrayLaw hc) (subsetLaw θ hθ μ) :=
  isProjectiveLimit_projectiveLimit hc.projective

/-- Kolmogorov's law has exactly the prescribed finite orbital distributions. -/
theorem rawArrayLaw_ofRaw {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) (N : ℕ) :
    (rawArrayLaw hc).map (Rows.ofRaw N) = finiteLaw θ hθ N (μ N) := by
  have he := congrArg (fun ν : Measure ((i : Finset.range (N + 1)) → Tuple i) =>
    ν.map (Rows.assemble N)) (rawArrayLaw_projectiveLimit hc (Finset.range (N + 1)))
  rw [Measure.map_map (Rows.measurable_assemble N) (Finset.measurable_restrict _),
    hc.subsetLaw_at_level _ N (fun _ hi => Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
    Measure.map_map (Rows.measurable_assemble N) (Rows.measurable_select _ _ _)] at he
  have hleft : Rows.assemble N ∘ (Finset.range (N + 1)).restrict = Rows.ofRaw N :=
    funext (Rows.assemble_restrict N)
  have hright : Rows.assemble N ∘ Rows.select N (Finset.range (N + 1))
      (fun _ hi => Nat.le_of_lt_succ (Finset.mem_range.mp hi)) = id :=
    funext (Rows.assemble_select N)
  rw [hleft, hright, Measure.map_id] at he
  exact he

/-- All interlacing inequalities hold on one common probability-one event. -/
theorem rawArrayLaw_ae_interlacing {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) :
    ∀ᵐ r ∂rawArrayLaw hc, ∀ N, Interlaces (r N) (r (N + 1)) := by
  rw [ae_all_iff]
  intro N
  have he := finiteLaw_ae_interlacing θ hθ (N + 1) (μ (N + 1))
  rw [← rawArrayLaw_ofRaw hc (N + 1)] at he
  have hg := (ae_map_iff (Rows.measurable_ofRaw _).aemeasurable
    (Rows.measurableSet_interlacing _)).mp he
  filter_upwards [hg] with r hr
  simpa only [Rows.row_ofRaw] using Rows.interlaces_row hr (le_refl (N + 1))

end OV.Orbital
