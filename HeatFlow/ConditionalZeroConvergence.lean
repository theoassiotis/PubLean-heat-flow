module

public import HeatFlow.WeightedPolynomialNorm
public import HeatFlow.HeatBasic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
A conditional boundary reduction following arXiv:2608.05185v2, Lemma 6.1
and Proposition 6.2. The deterministic weighted zero-convergence criterion and
the actual expected weighted-norm estimate remain explicit inputs.

In the source application, `α` is the arcsine measure of an interval containing
the support of the limiting probability, and `U` is its continuous logarithmic
potential. This module does not establish those source conditions or the
weighted extremality criterion, and does not prove the expected bound moment-transfer and target-moment.
Consequently these theorems are not proofs of Theorem 1.2 or Corollary 1.3.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The exact deterministic criterion required by this conditional reduction.
It is an explicit hypothesis, not an assertion for arbitrary `α`, `U`, or `μ`.
For Lemma 6.1 the measure and potential must be the paper's interval arcsine
measure and continuous limiting logarithmic potential. The normalization uses
positive degree `n + 1`; the subexponential rate uses `n`.
-/
def WeightedZeroConvergenceCriterion (α : Measure ℂ) (U : ℂ → ℝ)
    (μ : Measure ℂ) : Prop :=
  ∀ p : ℕ → Polynomial ℂ,
    (∀ n, (p n).Monic) →
    (∀ n, (p n).natDegree = n + 1) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      weightedPolynomialNormSq α U (n + 1) (p n) ≤ Real.exp (ε * (n : ℝ))) →
    Weakly atTop (fun n => zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (p n)) μ

/-- An explicitly supplied deterministic weighted criterion applies almost
surely to random polynomials when their genuine weighted norms are integrable
and their actual expected weighted integrals satisfy a subexponential bound.
The countably many monicity and degree conditions hold on one common event.
-/
theorem ae_weakly_zeroMeasure_of_weighted_integral_bound
    (P : Measure Ω) [IsFiniteMeasure P] (α : Measure ℂ) (U : ℂ → ℝ) (μ : Measure ℂ)
    (hcriterion : WeightedZeroConvergenceCriterion α U μ)
    (q : ℕ → Ω → Polynomial ℂ)
    (hpoly : ∀ n, ∀ᵐ ω ∂P, (q n ω).Monic ∧ (q n ω).natDegree = n + 1)
    (hinner : WeightedPolynomialNormIntegrable P α U q)
    (houter : ∀ n, Integrable (fun ω => weightedPolynomialNormSq α U (n + 1) (q n ω)) P)
    (hmean : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∫ ω, ∫ z : ℂ, ‖(q n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂α ∂P) ≤ Real.exp (ε * (n : ℝ))) :
    ∀ᵐ ω ∂P, Weakly atTop
      (fun n => zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (q n ω)) μ := by
  filter_upwards [ae_all_iff.mpr hpoly,
    ae_forall_eventually_weightedPolynomialNormSq_le_exp P α U q hinner houter hmean]
    with ω hq hnorm
  exact hcriterion (fun n => q n ω) (fun n => (hq n).1) (fun n => (hq n).2) hnorm

/-- Heat transforms of characteristic polynomials, indexed by positive matrix
size `n + 1`. The matrices may have any coupling across indices. -/
def heatCharpolySequence (t : ℕ → ℂ)
    (A : (n : ℕ) → Ω → Mat ⟨n + 1, Nat.succ_pos n⟩) : ℕ → Ω → Polynomial ℂ :=
  fun n ω => heat ⟨n + 1, Nat.succ_pos n⟩ (t n) (A n ω).charpoly

omit [MeasurableSpace Ω] in
theorem heatCharpolySequence_monic (t : ℕ → ℂ)
    (A : (n : ℕ) → Ω → Mat ⟨n + 1, Nat.succ_pos n⟩) (n : ℕ) (ω : Ω) :
    (heatCharpolySequence t A n ω).Monic :=
  monic_heat _ _ (Matrix.charpoly_monic _)

omit [MeasurableSpace Ω] in
theorem heatCharpolySequence_natDegree (t : ℕ → ℂ)
    (A : (n : ℕ) → Ω → Mat ⟨n + 1, Nat.succ_pos n⟩) (n : ℕ) (ω : Ω) :
    (heatCharpolySequence t A n ω).natDegree = n + 1 := by
  exact (natDegree_heat (⟨n + 1, Nat.succ_pos n⟩ : Size) (t n) (A n ω).charpoly).trans
    (by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; rfl)

/-- The conditional zero-convergence reduction for the checked heat transform of
matrix characteristic polynomials. Monicity and degree are discharged by heat
algebra and the characteristic-polynomial identities. The deterministic
criterion and the probabilistic expected-norm estimate are hypotheses.
-/
theorem ae_weakly_zeroMeasure_heat_charpoly_of_weighted_integral_bound
    (P : Measure Ω) [IsFiniteMeasure P] (α : Measure ℂ) (U : ℂ → ℝ) (μ : Measure ℂ)
    (hcriterion : WeightedZeroConvergenceCriterion α U μ)
    (t : ℕ → ℂ) (A : (n : ℕ) → Ω → Mat ⟨n + 1, Nat.succ_pos n⟩)
    (hinner : WeightedPolynomialNormIntegrable P α U (heatCharpolySequence t A))
    (houter : ∀ n, Integrable (fun ω =>
      weightedPolynomialNormSq α U (n + 1) (heatCharpolySequence t A n ω)) P)
    (hmean : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∫ ω, ∫ z : ℂ, ‖(heatCharpolySequence t A n ω).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂α ∂P) ≤ Real.exp (ε * (n : ℝ))) :
    ∀ᵐ ω ∂P, Weakly atTop (fun n =>
      zeroMeasure ⟨n + 1, Nat.succ_pos n⟩
        (heat ⟨n + 1, Nat.succ_pos n⟩ (t n) (A n ω).charpoly)) μ := by
  apply ae_weakly_zeroMeasure_of_weighted_integral_bound P α U μ hcriterion
    (heatCharpolySequence t A) _ hinner houter hmean
  intro n
  exact ae_of_all P fun ω =>
    ⟨heatCharpolySequence_monic t A n ω, heatCharpolySequence_natDegree t A n ω⟩

end HeatFlow
