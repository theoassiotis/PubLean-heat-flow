module

public import HeatFlow.ConditionalZeroConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
The Fubini step in arXiv:2608.05185v2, Proposition 6.2. Product
integrability and a bound on each marginal expected weighted integrand are
explicit inputs. The integration measure `α` is a probability, as is the
paper's interval arcsine measure. Neither the Gaussian moment-transfer theorem
nor the determinant estimate is proved here. Zero-convergence conclusions
also retain the deterministic weighted criterion as an explicit hypothesis.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace HeatFlow

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- Fubini followed by integration of an almost-everywhere marginal bound over
a probability measure. Product integrability prevents vacuous Bochner means. -/
theorem integral_integral_le_const_of_ae_integral_le
    (P : Measure Ω) [SFinite P] (α : Measure X) [IsProbabilityMeasure α]
    (f : Ω → X → ℝ) (hint : Integrable (Function.uncurry f) (P.prod α))
    {C : ℝ} (hbound : ∀ᵐ z ∂α, (∫ ω, f ω z ∂P) ≤ C) :
    (∫ ω, ∫ z, f ω z ∂α ∂P) ≤ C := by
  rw [integral_integral_swap hint]
  simpa using integral_mono_ae hint.integral_prod_right (integrable_const C) hbound

/-- Integrability of the actual weighted-polynomial integrand on the product
space. This supplies both samplewise norm integrability and integrability of
the resulting random norms, rather than assigning zero to divergent integrals. -/
def WeightedPolynomialProductIntegrable (P : Measure Ω) (α : Measure ℂ)
    (U : ℂ → ℝ) (q : ℕ → Ω → Polynomial ℂ) : Prop :=
  ∀ n, Integrable (fun x : Ω × ℂ => ‖(q n x.1).eval x.2‖ ^ 2 *
    Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U x.2)) (P.prod α)

theorem WeightedPolynomialProductIntegrable.inner
    {P : Measure Ω} [SFinite P] {α : Measure ℂ} [SFinite α]
    {U : ℂ → ℝ} {q : ℕ → Ω → Polynomial ℂ}
    (hprod : WeightedPolynomialProductIntegrable P α U q) :
    WeightedPolynomialNormIntegrable P α U q := by
  intro n
  exact (hprod n).prod_right_ae

theorem WeightedPolynomialProductIntegrable.outer
    {P : Measure Ω} {α : Measure ℂ} [SFinite α]
    {U : ℂ → ℝ} {q : ℕ → Ω → Polynomial ℂ}
    (hprod : WeightedPolynomialProductIntegrable P α U q) :
    ∀ n, Integrable (fun ω => weightedPolynomialNormSq α U (n + 1) (q n ω)) P := by
  intro n
  exact (hprod n).integral_prod_left

/-- The exact expected weighted-norm identity, with the order of integration
changed using product integrability. No independence assumption is involved. -/
theorem integral_weightedPolynomialNormSq_eq_integral_expectation
    (P : Measure Ω) [SFinite P] (α : Measure ℂ) [SFinite α]
    (U : ℂ → ℝ) (q : ℕ → Ω → Polynomial ℂ)
    (hprod : WeightedPolynomialProductIntegrable P α U q) (n : ℕ) :
    (∫ ω, weightedPolynomialNormSq α U (n + 1) (q n ω) ∂P) =
      ∫ z : ℂ, ∫ ω, ‖(q n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂P ∂α := by
  exact integral_integral_swap (hprod n)

/-- The marginal expected-integrand estimate is an explicit hypothesis.
Fubini integrates it into the actual expected weighted-norm estimate needed by
Markov and Borel--Cantelli. -/
theorem eventually_integral_weightedPolynomialNormSq_le_exp_of_pointwise_bound
    (P : Measure Ω) [SFinite P] (α : Measure ℂ) [IsProbabilityMeasure α]
    (U : ℂ → ℝ) (q : ℕ → Ω → Polynomial ℂ)
    (hprod : WeightedPolynomialProductIntegrable P α U q)
    (hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᵐ z ∂α,
      (∫ ω, ‖(q n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂P) ≤ Real.exp (ε * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∫ ω, ∫ z : ℂ, ‖(q n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂α ∂P) ≤ Real.exp (ε * (n : ℝ)) := by
  intro ε hε
  filter_upwards [hpoint ε hε] with n hn
  exact integral_integral_le_const_of_ae_integral_le P α
    (fun ω z => ‖(q n ω).eval z‖ ^ 2 *
      Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z)) (hprod n) hn

/-- The expected-norm estimate with the product-integrability and marginal expectation
inputs exposed. Fubini gives inner and outer integrability. -/
theorem ae_forall_eventually_weightedPolynomialNormSq_le_exp_of_pointwise_bound
    (P : Measure Ω) [IsFiniteMeasure P] (α : Measure ℂ) [IsProbabilityMeasure α]
    (U : ℂ → ℝ) (q : ℕ → Ω → Polynomial ℂ)
    (hprod : WeightedPolynomialProductIntegrable P α U q)
    (hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᵐ z ∂α,
      (∫ ω, ‖(q n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂P) ≤ Real.exp (ε * (n : ℝ))) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      weightedPolynomialNormSq α U (n + 1) (q n ω) ≤ Real.exp (ε * (n : ℝ)) := by
  exact ae_forall_eventually_weightedPolynomialNormSq_le_exp P α U q
    hprod.inner hprod.outer
    (eventually_integral_weightedPolynomialNormSq_le_exp_of_pointwise_bound P α U q hprod hpoint)

/-- Conditional zero convergence from a genuine product-integrable weighted
integrand and its marginal expected bound. The full deterministic weighted
criterion is retained, and no Gaussian estimate is silently supplied. -/
theorem ae_weakly_zeroMeasure_of_pointwise_weighted_integral_bound
    (P : Measure Ω) [IsFiniteMeasure P] (α : Measure ℂ) [IsProbabilityMeasure α]
    (U : ℂ → ℝ) (μ : Measure ℂ)
    (hcriterion : WeightedZeroConvergenceCriterion α U μ)
    (q : ℕ → Ω → Polynomial ℂ)
    (hpoly : ∀ n, ∀ᵐ ω ∂P, (q n ω).Monic ∧ (q n ω).natDegree = n + 1)
    (hprod : WeightedPolynomialProductIntegrable P α U q)
    (hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᵐ z ∂α,
      (∫ ω, ‖(q n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂P) ≤ Real.exp (ε * (n : ℝ))) :
    ∀ᵐ ω ∂P, Weakly atTop
      (fun n => zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (q n ω)) μ := by
  exact ae_weakly_zeroMeasure_of_weighted_integral_bound P α U μ hcriterion q hpoly
    hprod.inner hprod.outer
    (eventually_integral_weightedPolynomialNormSq_le_exp_of_pointwise_bound P α U q hprod hpoint)

/-- The heat-characteristic-polynomial specialization. Its algebraic monicity
and degree requirements are discharged, while the deterministic criterion,
product integrability, and marginal expectation bound remain explicit. -/
theorem ae_weakly_zeroMeasure_heat_charpoly_of_pointwise_weighted_integral_bound
    (P : Measure Ω) [IsFiniteMeasure P] (α : Measure ℂ) [IsProbabilityMeasure α]
    (U : ℂ → ℝ) (μ : Measure ℂ)
    (hcriterion : WeightedZeroConvergenceCriterion α U μ)
    (t : ℕ → ℂ) (A : (n : ℕ) → Ω → Mat ⟨n + 1, Nat.succ_pos n⟩)
    (hprod : WeightedPolynomialProductIntegrable P α U (heatCharpolySequence t A))
    (hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᵐ z ∂α,
      (∫ ω, ‖(heatCharpolySequence t A n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂P) ≤ Real.exp (ε * (n : ℝ))) :
    ∀ᵐ ω ∂P, Weakly atTop (fun n =>
      zeroMeasure ⟨n + 1, Nat.succ_pos n⟩
        (heat ⟨n + 1, Nat.succ_pos n⟩ (t n) (A n ω).charpoly)) μ := by
  exact ae_weakly_zeroMeasure_heat_charpoly_of_weighted_integral_bound P α U μ hcriterion t A
    hprod.inner hprod.outer
    (eventually_integral_weightedPolynomialNormSq_le_exp_of_pointwise_bound P α U
      (heatCharpolySequence t A) hprod hpoint)


/-- A pointwise equality of expected weighted integrands transfers actual
expected weighted norms. Both product integrability assumptions are explicit,
so Fubini applies on both sides. This is a conditional adapter, not a proof of
the source's Gaussian moment-transfer identity. -/
theorem integral_weightedPolynomialNormSq_eq_of_expected_transfer
    (P : Measure Ω) [SFinite P] (α : Measure ℂ) [SFinite α]
    (U : ℂ → ℝ) (q r : ℕ → Ω → Polynomial ℂ)
    (hqprod : WeightedPolynomialProductIntegrable P α U q)
    (hrprod : WeightedPolynomialProductIntegrable P α U r)
    (htransfer : ∀ n, ∀ᵐ z ∂α,
      (∫ ω, ‖(q n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂P) =
      ∫ ω, ‖(r n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂P) (n : ℕ) :
    (∫ ω, weightedPolynomialNormSq α U (n + 1) (q n ω) ∂P) =
      ∫ ω, weightedPolynomialNormSq α U (n + 1) (r n ω) ∂P := by
  rw [integral_weightedPolynomialNormSq_eq_integral_expectation P α U q hqprod n,
    integral_weightedPolynomialNormSq_eq_integral_expectation P α U r hrprod n]
  exact integral_congr_ae (htransfer n)

/-- A conditional boundary reduction separating expected-integrand transfer
from the target marginal bound. Both estimates remain explicit
hypotheses, together with product integrability and the deterministic weighted
criterion. The target polynomial family needs no zero-convergence hypothesis. -/
theorem ae_weakly_zeroMeasure_of_expected_weighted_transfer
    (P : Measure Ω) [IsFiniteMeasure P] (α : Measure ℂ) [IsProbabilityMeasure α]
    (U : ℂ → ℝ) (μ : Measure ℂ)
    (hcriterion : WeightedZeroConvergenceCriterion α U μ)
    (q r : ℕ → Ω → Polynomial ℂ)
    (hpoly : ∀ n, ∀ᵐ ω ∂P, (q n ω).Monic ∧ (q n ω).natDegree = n + 1)
    (hqprod : WeightedPolynomialProductIntegrable P α U q)
    (hrprod : WeightedPolynomialProductIntegrable P α U r)
    (htransfer : ∀ n, ∀ᵐ z ∂α,
      (∫ ω, ‖(q n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂P) =
      ∫ ω, ‖(r n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂P)
    (htarget : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᵐ z ∂α,
      (∫ ω, ‖(r n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂P) ≤ Real.exp (ε * (n : ℝ))) :
    ∀ᵐ ω ∂P, Weakly atTop
      (fun n => zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (q n ω)) μ := by
  apply ae_weakly_zeroMeasure_of_weighted_integral_bound P α U μ hcriterion q hpoly
    hqprod.inner hqprod.outer
  intro ε hε
  filter_upwards [eventually_integral_weightedPolynomialNormSq_le_exp_of_pointwise_bound
    P α U r hrprod htarget ε hε] with n hn
  change (∫ ω, weightedPolynomialNormSq α U (n + 1) (q n ω) ∂P) ≤ _
  rw [integral_weightedPolynomialNormSq_eq_of_expected_transfer P α U q r hqprod hrprod
    htransfer n]
  exact hn

end HeatFlow
