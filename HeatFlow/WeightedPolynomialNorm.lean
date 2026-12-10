module

public import HeatFlow.WeightedNormTransfer
public import HeatFlow.Definitions

/-!
The actual weighted polynomial integral in arXiv:2608.05185v2, Lemma 6.1
and Proposition 6.2. For the paper, `α` is the arcsine measure on the chosen
interval and `U` is the limiting logarithmic potential. These results only
transfer an explicitly assumed expected-norm estimate to an almost-sure bound.
Application to boundary zero convergence uses an expected-norm bound and a weighted polynomial criterion.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The squared weighted polynomial norm. The measure may already be restricted
to its integration set. Applications must establish integrability of this real
integrand; otherwise the Bochner integral alone does not represent a norm. -/
def weightedPolynomialNormSq (α : Measure ℂ) (U : ℂ → ℝ) (N : ℕ)
    (p : Polynomial ℂ) : ℝ :=
  ∫ z : ℂ, ‖p.eval z‖ ^ 2 * Real.exp (-2 * (N : ℝ) * U z) ∂α

theorem weightedPolynomialNormSq_nonneg (α : Measure ℂ) (U : ℂ → ℝ) (N : ℕ)
    (p : Polynomial ℂ) : 0 ≤ weightedPolynomialNormSq α U N p := by
  apply integral_nonneg
  intro z
  positivity

/-- The explicit samplewise integrability condition that makes the defining
Bochner integral a genuine weighted squared norm. -/
def WeightedPolynomialNormIntegrable (P : Measure Ω) (α : Measure ℂ)
    (U : ℂ → ℝ) (q : ℕ → Ω → Polynomial ℂ) : Prop :=
  ∀ n, ∀ᵐ ω ∂P,
    Integrable (fun z : ℂ => ‖(q n ω).eval z‖ ^ 2 *
      Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z)) α

/-- Conditional expected-norm estimate: a subexponential bound on the actual expected weighted
integral implies an almost-sure subexponential bound on that integral. Both
inner integrability and integrability of the resulting random norms are explicit.
The index `n` represents polynomial degree `n + 1`.
-/
theorem ae_forall_eventually_weightedPolynomialNormSq_le_exp
    (P : Measure Ω) [IsFiniteMeasure P] (α : Measure ℂ) (U : ℂ → ℝ)
    (q : ℕ → Ω → Polynomial ℂ)
    (_hinner : WeightedPolynomialNormIntegrable P α U q)
    (houter : ∀ n, Integrable (fun ω => weightedPolynomialNormSq α U (n + 1) (q n ω)) P)
    (hmean : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∫ ω, ∫ z : ℂ, ‖(q n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂α ∂P) ≤ Real.exp (ε * (n : ℝ))) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      weightedPolynomialNormSq α U (n + 1) (q n ω) ≤ Real.exp (ε * (n : ℝ)) := by
  apply ae_forall_eventually_le_exp_of_subexponential_integral P
    (fun n ω => weightedPolynomialNormSq α U (n + 1) (q n ω)) houter
  · intro n
    exact ae_of_all P fun ω => weightedPolynomialNormSq_nonneg α U (n + 1) (q n ω)
  · exact hmean

/-- The conditional logarithmic upper rate, including vanishing norms. -/
theorem ae_forall_eventually_log_weightedPolynomialNormSq_div_le
    (P : Measure Ω) [IsFiniteMeasure P] (α : Measure ℂ) (U : ℂ → ℝ)
    (q : ℕ → Ω → Polynomial ℂ)
    (_hinner : WeightedPolynomialNormIntegrable P α U q)
    (houter : ∀ n, Integrable (fun ω => weightedPolynomialNormSq α U (n + 1) (q n ω)) P)
    (hmean : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∫ ω, ∫ z : ℂ, ‖(q n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂α ∂P) ≤ Real.exp (ε * (n : ℝ))) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Real.log (weightedPolynomialNormSq α U (n + 1) (q n ω)) / (n : ℝ) ≤ ε := by
  apply ae_forall_eventually_log_div_le_of_subexponential_integral P
    (fun n ω => weightedPolynomialNormSq α U (n + 1) (q n ω)) houter
  · intro n
    exact ae_of_all P fun ω => weightedPolynomialNormSq_nonneg α U (n + 1) (q n ω)
  · exact hmean

end HeatFlow
