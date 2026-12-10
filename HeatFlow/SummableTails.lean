module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
The first Borel–Cantelli mechanism used in arXiv:2608.05185v2, Lemma 3.3
and Propositions 4.3 and 6.2. Only marginal deviation bounds enter the proofs.
The common events below intersect countably many conditions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace HeatFlow

variable {Ω E ι : Type*} [MeasurableSpace Ω]

/-- Summable marginal distance tails at a countable neighborhood basis imply
almost-everywhere convergence. The measure and maps need no further hypotheses. -/
theorem ae_tendsto_of_tsum_tails_ne_top [PseudoMetricSpace E] (μ : Measure Ω)
    (F : ℕ → Ω → E) (G : Ω → E)
    (h : ∀ k : ℕ, (∑' n, μ {ω | 1 / (k + 1 : ℝ) < dist (F n ω) (G ω)}) ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)) := by
  have hk (k : ℕ) := ae_eventually_notMem (h k)
  filter_upwards [ae_all_iff.mpr hk] with ω hω
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hkε⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hω k)
  refine ⟨n, fun m hm => lt_of_le_of_lt ?_ hkε⟩
  exact not_lt.mp (hn m hm)

/-- A finite marginal tail sum at every positive tolerance implies a.e. convergence. -/
theorem ae_tendsto_of_tsum_tails_ne_top_all [PseudoMetricSpace E] (μ : Measure Ω)
    (F : ℕ → Ω → E) (G : Ω → E)
    (h : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | ε < dist (F n ω) (G ω)}) ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)) := by
  apply ae_tendsto_of_tsum_tails_ne_top μ F G
  intro k
  exact h _ (one_div_pos.mpr (Nat.cast_add_one_pos k))

/-- Real random statistics converge to zero from summable marginal deviations. -/
theorem ae_tendsto_zero_of_tsum_tails_ne_top (μ : Measure Ω) (F : ℕ → Ω → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | ε < |F n ω|}) ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
  apply ae_tendsto_of_tsum_tails_ne_top_all μ F (fun _ => 0)
  simpa only [Real.dist_eq, sub_zero] using h

/-- Countably many statistics converge on a single common event of full measure. -/
theorem ae_forall_tendsto_of_tsum_tails_ne_top [Countable ι] [PseudoMetricSpace E]
    (μ : Measure Ω) (F : ι → ℕ → Ω → E) (G : ι → Ω → E)
    (h : ∀ i, ∀ ε : ℝ, 0 < ε →
      (∑' n, μ {ω | ε < dist (F i n ω) (G i ω)}) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => F i n ω) atTop (𝓝 (G i ω)) :=
  ae_all_iff.mpr (fun i => ae_tendsto_of_tsum_tails_ne_top_all μ (F i) (G i) (h i))

theorem ae_forall_tendsto_zero_of_tsum_tails_ne_top [Countable ι]
    (μ : Measure Ω) (F : ι → ℕ → Ω → ℝ)
    (h : ∀ i, ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | ε < |F i n ω|}) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => F i n ω) atTop (𝓝 0) :=
  ae_all_iff.mpr (fun i => ae_tendsto_zero_of_tsum_tails_ne_top μ (F i) (h i))

/-- On a finite measure space the usual real-valued summability condition suffices. -/
theorem ae_tendsto_zero_of_summable_tails (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : ℕ → Ω → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → Summable (fun n => μ.real {ω | ε < |F n ω|})) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
  apply ae_tendsto_zero_of_tsum_tails_ne_top μ F
  intro ε hε
  have heq (s : Set Ω) : ENNReal.ofReal (μ.real s) = μ s :=
    ofReal_measureReal (measure_ne_top μ s)
  simpa only [heq] using (h ε hε).tsum_ofReal_ne_top

/-- The real-valued summability criterion holds simultaneously for a countable family. -/
theorem ae_forall_tendsto_zero_of_summable_tails [Countable ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : ι → ℕ → Ω → ℝ)
    (h : ∀ i, ∀ ε : ℝ, 0 < ε → Summable (fun n => μ.real {ω | ε < |F i n ω|})) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => F i n ω) atTop (𝓝 0) :=
  ae_all_iff.mpr (fun i => ae_tendsto_zero_of_summable_tails μ (F i) (h i))

/-- Exponentially decaying real sequences are summable. -/
theorem summable_mul_exp_neg_nat (C c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℕ => C * Real.exp (-c * (n : ℝ))) := by
  have he := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)
  simpa only [mul_comm] using he.mul_left C

/-- Exponential marginal tail bounds give a.e. convergence with arbitrary coupling. -/
theorem ae_tendsto_zero_of_exp_tail_bound (μ : Measure Ω) (F : ℕ → Ω → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ,
      μ {ω | ε < |F n ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ)))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
  apply ae_tendsto_zero_of_tsum_tails_ne_top μ F
  intro ε hε
  obtain ⟨C, c, hc, hbound⟩ := h ε hε
  exact ne_top_of_le_ne_top (summable_mul_exp_neg_nat C c hc).tsum_ofReal_ne_top
    (tsum_le_tsum hbound)

/-- A real-probability formulation of the exponential marginal tail criterion. -/
theorem ae_tendsto_zero_of_real_exp_tail_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : ℕ → Ω → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ,
      μ.real {ω | ε < |F n ω|} ≤ C * Real.exp (-c * (n : ℝ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
  apply ae_tendsto_zero_of_summable_tails μ F
  intro ε hε
  obtain ⟨C, c, hc, hbound⟩ := h ε hε
  exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hbound
    (summable_mul_exp_neg_nat C c hc)

end HeatFlow
