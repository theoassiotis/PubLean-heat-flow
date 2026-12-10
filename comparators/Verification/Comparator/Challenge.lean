import HeatFlow.Definitions

/-! Source: arXiv:2608.05185v2, printed pp. 2–4.

These types spell out the main statements using the shared mathematical definitions.
The three placeholders belong to the comparator challenge only.
-/

noncomputable section

open HeatFlow MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace HeatFlowComparator

theorem theorem11 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (s s₀ : ℝ) (d κ₀ κ₁ : ℂ)
    (Y Z₀ Z₁ : RandomMatrixSequence Ω) (bN : Size → ℂ) (b : ℂ) :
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
      (translate b (ellipticMeasure S c₁)) := by
  sorry

theorem theorem12 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (s : ℝ) (u c₀ : ℂ) (A : MatrixSequence)
    (μ₀ : ProbabilityMeasure ℝ) (bN : Size → ℂ) (b : ℂ)
    (Z₀ Z₁ : RandomMatrixSequence Ω) :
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
        (affineReal b u (μ : Measure ℝ))) := by
  sorry

theorem corollary13 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : RandomMatrixSequence Ω) :
  (∀ N, Ginibre P N (G N)) →
  ∀ᵐ ω ∂P,
    Weakly atTop (fun N => zeroMeasure N (heat N (-1) (G N ω).charpoly))
      ((semicircleMeasure 1).map Complex.ofReal) := by
  sorry

end HeatFlowComparator
