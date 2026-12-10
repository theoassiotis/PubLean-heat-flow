module

public import HeatFlow.Definitions

/-!
The proposition bodies for the main results. Their proofs are the exported
declarations in the corresponding theorem and corollary modules.

Pinned source: arXiv:2608.05185v2, Theorems 1.1–1.2 and Corollary 1.3, printed pp.2–4.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace HeatFlow.Draft

/-- Exact source target for Theorem 1.1, Eqs. (6)–(7), printed pp.2–3.
Both convergences hold on one full-probability event for every admissible coupling. -/
def theorem11Target {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (s s₀ : ℝ) (d κ₀ κ₁ : ℂ)
    (Y Z₀ Z₁ : RandomMatrixSequence Ω) (bN : Size → ℂ) (b : ℂ) : Prop :=
  0 < s → 0 ≤ s₀ → ‖d‖ ≤ s₀ → ‖κ₀‖ ≤ s → ‖κ₁‖ ≤ s →
  (∀ N, EllipticGaussian P N s₀ d (Y N)) →
  (∀ N, EllipticGaussian P N s κ₀ (Z₀ N)) →
  (∀ N, EllipticGaussian P N s κ₁ (Z₁ N)) →
  SourcePerturbationsIndependent P Y Z₀ Z₁ →
  ‖d + κ₀‖ < s₀ + s → ‖d + κ₁‖ < s₀ + s →
  Tendsto bN atTop (𝓝 b) →
  let S := s₀ + s
  let c₀ := d + κ₀
  let c₁ := d + κ₁
  let p := fun N ω => (bN N • (1 : Mat N) + Y N ω + Z₀ N ω).charpoly
  let q := fun N ω => covarianceHeat N c₀ c₁ (p N ω)
  ∀ᵐ ω ∂P,
    Weakly atTop (fun N => zeroMeasure N (q N ω))
      (translate b (ellipticMeasure S c₁)) ∧
    Weakly atTop
      (fun N => eigenvalueMeasure N (bN N • (1 : Mat N) + Y N ω + Z₁ N ω))
      (translate b (ellipticMeasure S c₁))

/-- Exact source target for Theorem 1.2, Eq. (11), printed p.4.
The target law is an explicit unique compactly supported real probability satisfying
Eqs. (8)–(10), specialized to semicircle addition. Existence is a conclusion, not an axiom
or extra input. The deterministic witness is chosen OUTSIDE the almost-sure quantifier. -/
def theorem12Target {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (s : ℝ) (u c₀ : ℂ) (A : MatrixSequence)
    (μ₀ : ProbabilityMeasure ℝ) (bN : Size → ℂ) (b : ℂ)
    (Z₀ Z₁ : RandomMatrixSequence Ω) : Prop :=
  0 < s → ‖u‖ = 1 → ‖c₀‖ ≤ s →
  (∀ N, (A N).IsHermitian) →
  (∃ M : ℝ, ∀ N, operatorNorm N (A N) ≤ M) →
  Weakly atTop (fun N => eigenvalueMeasure N (A N))
    ((μ₀ : Measure ℝ).map Complex.ofReal) →
  Tendsto bN atTop (𝓝 b) →
  (∀ N, EllipticGaussian P N s c₀ (Z₀ N)) →
  (∀ N, EllipticGaussian P N s ((s : ℂ) * u ^ 2) (Z₁ N)) →
  let c₁ := (s : ℂ) * u ^ 2
  let p := fun N ω => (bN N • (1 : Mat N) + u • A N + Z₀ N ω).charpoly
  let q := fun N ω => covarianceHeat N c₀ c₁ (p N ω)
  ∃ μ : ProbabilityMeasure ℝ,
    SemicircleAddition (μ₀ : Measure ℝ) s (μ : Measure ℝ) ∧
    (∀ ν : ProbabilityMeasure ℝ,
      SemicircleAddition (μ₀ : Measure ℝ) s (ν : Measure ℝ) → ν = μ) ∧
    (∀ᵐ ω ∂P,
      Weakly atTop (fun N => zeroMeasure N (q N ω))
        (affineReal b u (μ : Measure ℝ)) ∧
      Weakly atTop
        (fun N => eigenvalueMeasure N (bN N • (1 : Mat N) + u • A N + Z₁ N ω))
        (affineReal b u (μ : Measure ℝ)))

/-- Exact source target for Corollary 1.3, printed p.4.
The heat parameter is −1; the coefficient of the second derivative is −1/(2N).
The real semicircle measure is embedded into C, so convergence concerns all complex zeros. -/
def corollary13Target {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : RandomMatrixSequence Ω) : Prop :=
  (∀ N, Ginibre P N (G N)) →
  ∀ᵐ ω ∂P,
    Weakly atTop (fun N => zeroMeasure N (heat N (-1) (G N ω).charpoly))
      ((semicircleMeasure 1).map Complex.ofReal)

end HeatFlow.Draft
