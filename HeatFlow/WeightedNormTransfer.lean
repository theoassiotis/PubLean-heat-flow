module

public import HeatFlow.SummableTails
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The conditional Markov--Borel--Cantelli step used in arXiv:2608.05185v2,
Proposition 6.2. The expected weighted-norm estimate is an explicit input:
this module does not establish that estimate for the paper's random polynomials.
No independence between different indices is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An eventual exponential expectation bound gives a summable upper tail at any
strictly larger exponential rate. Integrability is essential: it excludes the
zero value assigned by the Bochner integral to nonintegrable functions. -/
theorem summable_exp_upper_tails_of_integral_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : ℕ → Ω → ℝ) (hint : ∀ n, Integrable (F n) μ)
    (hnonneg : ∀ n, 0 ≤ᵐ[μ] F n) {a b : ℝ} (hab : a < b)
    (hmean : ∀ᶠ n : ℕ in atTop, (∫ ω, F n ω ∂μ) ≤ Real.exp (a * (n : ℝ))) :
    Summable (fun n : ℕ => μ.real {ω | Real.exp (b * (n : ℝ)) ≤ F n ω}) := by
  have hs : Summable (fun n : ℕ => Real.exp (-(b - a) * (n : ℝ))) := by
    simpa using summable_mul_exp_neg_nat 1 (b - a) (sub_pos.mpr hab)
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [hmean] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  have hm := mul_meas_ge_le_integral_of_nonneg (hnonneg n) (hint n)
    (Real.exp (b * (n : ℝ)))
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (b * (n : ℝ)))).mp
  calc
    Real.exp (b * (n : ℝ)) * μ.real {ω | Real.exp (b * (n : ℝ)) ≤ F n ω}
        ≤ ∫ ω, F n ω ∂μ := hm
    _ ≤ Real.exp (a * (n : ℝ)) := hn
    _ = Real.exp (b * (n : ℝ)) * Real.exp (-(b - a) * (n : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- A larger exponential rate bounds the random statistic eventually, almost
surely, from a smaller eventual exponential expectation bound. -/
theorem ae_eventually_lt_exp_of_integral_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : ℕ → Ω → ℝ) (hint : ∀ n, Integrable (F n) μ)
    (hnonneg : ∀ n, 0 ≤ᵐ[μ] F n) {a b : ℝ} (hab : a < b)
    (hmean : ∀ᶠ n : ℕ in atTop, (∫ ω, F n ω ∂μ) ≤ Real.exp (a * (n : ℝ))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, F n ω < Real.exp (b * (n : ℝ)) := by
  have hs := summable_exp_upper_tails_of_integral_bound μ F hint hnonneg hab hmean
  have heq (s : Set Ω) : ENNReal.ofReal (μ.real s) = μ s :=
    ofReal_measureReal (measure_ne_top μ s)
  have ht : (∑' n : ℕ, μ {ω | Real.exp (b * (n : ℝ)) ≤ F n ω}) ≠ ∞ := by
    simpa only [heq] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem ht] with ω hω
  exact hω.mono fun n hn => lt_of_not_ge hn

/-- Subexponential expectations imply a subexponential bound on a single event
of full measure, simultaneously for every positive real rate. The maps may have
arbitrary coupling across indices. -/
theorem ae_forall_eventually_le_exp_of_subexponential_integral
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : ℕ → Ω → ℝ)
    (hint : ∀ n, Integrable (F n) μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] F n)
    (hmean : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, (∫ ω, F n ω ∂μ) ≤ Real.exp (ε * (n : ℝ))) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, F n ω ≤ Real.exp (ε * (n : ℝ)) := by
  have hk (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      F n ω < Real.exp ((1 / (k + 1 : ℝ)) * (n : ℝ)) := by
    have hp : 0 < 1 / (k + 1 : ℝ) := one_div_pos.mpr (Nat.cast_add_one_pos k)
    apply ae_eventually_lt_exp_of_integral_bound μ F hint hnonneg
      (a := (1 / (k + 1 : ℝ)) / 2) (by linarith)
    exact hmean _ (by positivity)
  filter_upwards [ae_all_iff.mpr hk] with ω hω
  intro ε hε
  obtain ⟨k, hkε⟩ := exists_nat_one_div_lt hε
  exact (hω k).mono fun n hn => hn.le.trans <| Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right hkε.le (Nat.cast_nonneg n)

/-- The corresponding upper logarithmic rate. The conclusion also applies when
some statistics vanish: Lean's real logarithm satisfies `Real.log 0 = 0`, and
only positive indices enter the eventual division. This is an upper bound,
not a claim that the logarithmic rate converges to zero. -/
theorem ae_forall_eventually_log_div_le_of_subexponential_integral
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : ℕ → Ω → ℝ)
    (hint : ∀ n, Integrable (F n) μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] F n)
    (hmean : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, (∫ ω, F n ω ∂μ) ≤ Real.exp (ε * (n : ℝ))) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, Real.log (F n ω) / (n : ℝ) ≤ ε := by
  filter_upwards [ae_forall_eventually_le_exp_of_subexponential_integral μ F hint hnonneg hmean,
    ae_all_iff.mpr hnonneg] with ω hω hpos
  change ∀ n, (0 : ℝ) ≤ F n ω at hpos
  intro ε hε
  filter_upwards [hω ε hε, eventually_ge_atTop 1] with n hn hnpos
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hnpos)
  apply (div_le_iff₀ hnreal).mpr
  rcases (hpos n).eq_or_lt with hz | hz
  · rw [← hz, Real.log_zero]
    positivity
  · exact (Real.log_le_iff_le_exp hz).mpr hn

end HeatFlow
