module

public import HeatFlow.CountableWeakTests
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped Topology NNReal

namespace HeatFlow

/-- The bounded Lipschitz lower envelope of a bounded continuous real function. -/
def boundedLipschitzEnvelope {X : Type*} [PseudoMetricSpace X]
    (f : BoundedContinuousFunction X ℝ) (K : ℝ≥0) (x : X) : ℝ :=
  ⨅ y, f y + (K : ℝ) * dist x y

private theorem envelope_bddBelow {X : Type*} [PseudoMetricSpace X]
    (f : BoundedContinuousFunction X ℝ) (K : ℝ≥0) (x : X) :
    BddBelow (Set.range (fun y => f y + (K : ℝ) * dist x y)) := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hf := neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y)
  have hd := mul_nonneg K.coe_nonneg (dist_nonneg : 0 ≤ dist x y)
  linarith

theorem boundedLipschitzEnvelope_le {X : Type*} [PseudoMetricSpace X]
    (f : BoundedContinuousFunction X ℝ) (K : ℝ≥0) (x : X) :
    boundedLipschitzEnvelope f K x ≤ f x := by
  simpa [boundedLipschitzEnvelope] using ciInf_le (envelope_bddBelow f K x) x

theorem norm_boundedLipschitzEnvelope_le {X : Type*} [PseudoMetricSpace X]
    (f : BoundedContinuousFunction X ℝ) (K : ℝ≥0) (x : X) :
    ‖boundedLipschitzEnvelope f K x‖ ≤ ‖f‖ := by
  let : Nonempty X := ⟨x⟩
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · apply le_ciInf
    intro y
    have hf := neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y)
    have hd := mul_nonneg K.coe_nonneg (dist_nonneg : 0 ≤ dist x y)
    linarith
  · exact (boundedLipschitzEnvelope_le f K x).trans (le_abs_self _ |>.trans
      (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x))

theorem lipschitzWith_boundedLipschitzEnvelope {X : Type*} [PseudoMetricSpace X]
    (f : BoundedContinuousFunction X ℝ) (K : ℝ≥0) :
    LipschitzWith K (boundedLipschitzEnvelope f K) := by
  apply LipschitzWith.of_le_add_mul K
  intro x z
  let : Nonempty X := ⟨x⟩
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro y
  have h := ciInf_le (envelope_bddBelow f K x) y
  have hd := mul_le_mul_of_nonneg_left (dist_triangle x z y) K.coe_nonneg
  dsimp [boundedLipschitzEnvelope] at h ⊢
  linarith

/-- The lower envelopes increase pointwise to the original continuous function. -/
theorem tendsto_boundedLipschitzEnvelope {X : Type*} [PseudoMetricSpace X]
    (f : BoundedContinuousFunction X ℝ) (x : X) :
    Tendsto (fun n : ℕ => boundedLipschitzEnvelope f n x) atTop (𝓝 (f x)) := by
  let : Nonempty X := ⟨x⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt
      ((f x - a) / 2) (by linarith)
    obtain ⟨m, hm⟩ := exists_nat_gt ((2 * ‖f‖ + 1) / δ)
    filter_upwards [eventually_ge_atTop m] with n hn
    have hnδ : 2 * ‖f‖ + 1 < (n : ℝ) * δ := by
      have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact (div_lt_iff₀ hδ).mp (hm.trans_le hmn)
    have hlow : a < boundedLipschitzEnvelope f n x := by
      have hbound : min ((a + f x) / 2) (‖f‖ + 1) ≤
          boundedLipschitzEnvelope f n x := by
        apply le_ciInf
        intro y
        simp only [NNReal.coe_natCast]
        by_cases hy : dist y x < δ
        · have hc := hcont hy
          rw [Real.dist_eq] at hc
          have hfy := (abs_lt.mp hc).1
          have hp : 0 ≤ (n : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
          have := min_le_left ((a + f x) / 2) (‖f‖ + 1)
          linarith
        · have hd : δ ≤ dist x y := by simpa [dist_comm] using le_of_not_gt hy
          have hd' := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n : (0:ℝ) ≤ n)
          have hfy := neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y)
          have := min_le_right ((a + f x) / 2) (‖f‖ + 1)
          linarith
      have hf := le_abs_self (f x) |>.trans
        (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
      exact lt_of_lt_of_le (lt_min (by linarith) (by linarith)) hbound
    exact hlow
  · intro b hb
    exact Eventually.of_forall fun n => (boundedLipschitzEnvelope_le f n x).trans_lt hb

/-- A bundled bounded continuous version of the Lipschitz lower envelope. -/
def boundedLipschitzEnvelopeBCF {X : Type*} [PseudoMetricSpace X]
    (f : BoundedContinuousFunction X ℝ) (K : ℝ≥0) : BoundedContinuousFunction X ℝ where
  toFun := boundedLipschitzEnvelope f K
  continuous_toFun := (lipschitzWith_boundedLipschitzEnvelope f K).continuous
  map_bounded' := ⟨2 * ‖f‖, fun x y => by
    calc
      dist (boundedLipschitzEnvelope f K x) (boundedLipschitzEnvelope f K y) ≤
          ‖boundedLipschitzEnvelope f K x‖ + ‖boundedLipschitzEnvelope f K y‖ :=
        by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ 2 * ‖f‖ := by
        have := norm_boundedLipschitzEnvelope_le f K x
        have := norm_boundedLipschitzEnvelope_le f K y
        linarith⟩

/-- Lower envelope integrals recover the original integral under any finite measure. -/
theorem tendsto_integral_boundedLipschitzEnvelope {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : BoundedContinuousFunction X ℝ) :
    Tendsto (fun n : ℕ => ∫ x, boundedLipschitzEnvelope f n x ∂μ) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n
    exact (lipschitzWith_boundedLipschitzEnvelope f n).continuous.aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall (norm_boundedLipschitzEnvelope_le f n)
  · exact Eventually.of_forall (tendsto_boundedLipschitzEnvelope f)

/-- Integral convergence for the two sequences of lower envelopes squeezes the original test. -/
theorem tendsto_integral_of_boundedLipschitzEnvelope {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (l : Filter ι)
    (μ : ι → Measure X) (ν : Measure X) (hμ : ∀ i, IsFiniteMeasure (μ i))
    [IsFiniteMeasure ν] (f : BoundedContinuousFunction X ℝ)
    (hpos : ∀ n : ℕ, Tendsto (fun i => ∫ x, boundedLipschitzEnvelope f n x ∂μ i) l
      (𝓝 (∫ x, boundedLipschitzEnvelope f n x ∂ν)))
    (hneg : ∀ n : ℕ, Tendsto (fun i => ∫ x, boundedLipschitzEnvelope (-f) n x ∂μ i) l
      (𝓝 (∫ x, boundedLipschitzEnvelope (-f) n x ∂ν))) :
    Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n, hn⟩ := ((tendsto_integral_boundedLipschitzEnvelope ν f).eventually_const_lt ha).exists
    filter_upwards [(hpos n).eventually_const_lt hn] with i hi
    let := hμ i
    refine hi.trans_le (integral_mono ?_ ?_ (boundedLipschitzEnvelope_le f n))
    · exact (boundedLipschitzEnvelopeBCF f n).integrable (μ i)
    · exact f.integrable (μ i)
  · intro b hb
    have hnlim := (tendsto_integral_boundedLipschitzEnvelope ν (-f)).neg
    simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg, neg_neg] at hnlim
    obtain ⟨n, hn⟩ := (hnlim.eventually_lt_const hb).exists
    filter_upwards [((hneg n).neg).eventually_lt_const hn] with i hi
    let := hμ i
    refine lt_of_le_of_lt ?_ hi
    have hle := integral_mono ((boundedLipschitzEnvelopeBCF (-f) n).integrable (μ i))
      ((-f).integrable (μ i)) (boundedLipschitzEnvelope_le (-f) n)
    change (∫ x, boundedLipschitzEnvelope (-f) n x ∂μ i) ≤ (∫ x, (-f) x ∂μ i) at hle
    simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg] at hle
    linarith

/-- For a fixed limit probability, a countable family of bounded Lipschitz tests
characterizes weak convergence along every filter on a separable metric space. -/
theorem exists_countable_lipschitz_weakTests {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : ProbabilityMeasure X) :
    ∃ T : Set (BoundedContinuousFunction X ℝ), T.Countable ∧
      (∀ f ∈ T, ∃ L, LipschitzWith L f) ∧
      ∀ {ι : Type*} (l : Filter ι) (μ : ι → ProbabilityMeasure X),
        Weakly l (fun i => (μ i : Measure X)) (ν : Measure X) ↔
          ∀ f ∈ T, Tendsto (fun i => ∫ x, f x ∂(μ i : Measure X)) l
            (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  classical
  obtain ⟨S, hS, hdet⟩ := exists_countable_weakTests ν
  let T : Set (BoundedContinuousFunction X ℝ) :=
    (⋃ f ∈ S, ⋃ n : ℕ, {boundedLipschitzEnvelopeBCF f n}) ∪
      (⋃ f ∈ S, ⋃ n : ℕ, {boundedLipschitzEnvelopeBCF (-f) n})
  have hp (f) (hf : f ∈ S) (n : ℕ) : boundedLipschitzEnvelopeBCF f n ∈ T := by
    exact Or.inl (Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨hf,
      Set.mem_iUnion.mpr ⟨n, rfl⟩⟩⟩)
  have hn (f) (hf : f ∈ S) (n : ℕ) : boundedLipschitzEnvelopeBCF (-f) n ∈ T := by
    exact Or.inr (Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨hf,
      Set.mem_iUnion.mpr ⟨n, rfl⟩⟩⟩)
  refine ⟨T, ?_, ?_, ?_⟩
  · exact (hS.biUnion fun f _ => Set.countable_iUnion fun n => Set.countable_singleton _).union
      (hS.biUnion fun f _ => Set.countable_iUnion fun n => Set.countable_singleton _)
  · intro g hg
    rcases hg with hg | hg
    · obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hg
      obtain ⟨_, hf⟩ := Set.mem_iUnion.mp hf
      obtain ⟨n, rfl⟩ := Set.mem_iUnion.mp hf
      exact ⟨n, lipschitzWith_boundedLipschitzEnvelope f n⟩
    · obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hg
      obtain ⟨_, hf⟩ := Set.mem_iUnion.mp hf
      obtain ⟨n, rfl⟩ := Set.mem_iUnion.mp hf
      exact ⟨n, lipschitzWith_boundedLipschitzEnvelope (-f) n⟩
  · intro ι l μ
    constructor
    · exact fun h f _ => h f
    · intro h
      apply (hdet l μ).mpr
      intro f hf
      exact tendsto_integral_of_boundedLipschitzEnvelope l (fun i => (μ i : Measure X))
        (ν : Measure X) (fun i => inferInstance) f
        (fun n => h _ (hp f hf n)) (fun n => h _ (hn f hf n))

/-- Almost-sure convergence against each bounded globally Lipschitz real test implies
almost-sure weak convergence. No independence or measurability of the measure-valued maps is needed. -/
theorem ae_weakly_of_ae_tendsto_integral_lipschitz {X Ω ι : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Ω]
    (P : Measure Ω) (l : Filter ι) (μ : Ω → ι → Measure X) (ν : Measure X)
    (hμ : ∀ ω i, IsProbabilityMeasure (μ ω i)) (hν : IsProbabilityMeasure ν)
    (h : ∀ f : BoundedContinuousFunction X ℝ, (∃ L, LipschitzWith L f) → ∀ᵐ ω ∂P,
      Tendsto (fun i => ∫ z, f z ∂μ ω i) l (𝓝 (∫ z, f z ∂ν))) :
    ∀ᵐ ω ∂P, Weakly l (μ ω) ν := by
  let := hν
  apply ae_weakly_of_ae_tendsto_integral P l μ ν hμ hν
  intro f
  have hp : ∀ᵐ ω ∂P, ∀ n : ℕ,
      Tendsto (fun i => ∫ x, boundedLipschitzEnvelope f n x ∂μ ω i) l
        (𝓝 (∫ x, boundedLipschitzEnvelope f n x ∂ν)) := by
    apply ae_all_iff.mpr
    intro n
    exact h (boundedLipschitzEnvelopeBCF f n) ⟨n, lipschitzWith_boundedLipschitzEnvelope f n⟩
  have hn : ∀ᵐ ω ∂P, ∀ n : ℕ,
      Tendsto (fun i => ∫ x, boundedLipschitzEnvelope (-f) n x ∂μ ω i) l
        (𝓝 (∫ x, boundedLipschitzEnvelope (-f) n x ∂ν)) := by
    apply ae_all_iff.mpr
    intro n
    exact h (boundedLipschitzEnvelopeBCF (-f) n) ⟨n, lipschitzWith_boundedLipschitzEnvelope (-f) n⟩
  filter_upwards [hp, hn] with ω hp hn
  exact tendsto_integral_of_boundedLipschitzEnvelope l (μ ω) ν
    (fun i => by let := hμ ω i; infer_instance) f hp hn

end HeatFlow
