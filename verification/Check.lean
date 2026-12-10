import HeatFlow

noncomputable section

open HeatFlow MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace HeatFlow.ReleaseChecks

example {Ω : Type*} [MeasurableSpace Ω]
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
  exact HeatFlow.theorem11 P s s₀ d κ₀ κ₁ Y Z₀ Z₁ bN b

example {Ω : Type*} [MeasurableSpace Ω]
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
  exact HeatFlow.theorem12 P s u c₀ A μ₀ bN b Z₀ Z₁

example {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : RandomMatrixSequence Ω) :
  (∀ N, Ginibre P N (G N)) →
  ∀ᵐ ω ∂P,
    Weakly atTop (fun N => zeroMeasure N (heat N (-1) (G N ω).charpoly))
      ((semicircleMeasure 1).map Complex.ofReal) := by
  exact HeatFlow.corollary13 P G

example {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (l : Filter ι) (μ : ι → Measure X) (ν : Measure X) :
    Weakly l μ ν ↔
      ∀ f : BoundedContinuousFunction X ℝ,
        Tendsto (fun n => ∫ x, f x ∂μ n) l (𝓝 (∫ x, f x ∂ν)) := Iff.rfl

example (N : Size) (A : Mat N) :
    operatorNorm N A =
      ‖Matrix.toEuclideanCLM (n := Fin (N : ℕ)) (𝕜 := ℂ) A‖ := rfl

example (N : Size) (c₀ c₁ : ℂ) (p : Polynomial ℂ) :
    covarianceHeat N c₀ c₁ p = heat N (c₀ - c₁) p := rfl

open Polynomial in
example (N : Size) (t s : ℂ) (p : Polynomial ℂ) :
    heat N t (heat N s p) = heat N (t + s) p := heat_heat N t s p

example (N : Size) (t : ℂ) (p : Polynomial ℂ) :
    (heat N t p).Monic ↔ p.Monic := monic_heat_iff N t p

end HeatFlow.ReleaseChecks

#print axioms HeatFlow.theorem11
#print axioms HeatFlow.theorem12
#print axioms HeatFlow.corollary13
