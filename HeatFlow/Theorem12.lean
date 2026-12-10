module

public import HeatFlow.DeformedGUEMeanLimit
public import HeatFlow.DeformedGUESpectralConvergence
public import HeatFlow.Theorem12Reduction

@[expose] public section
noncomputable section

open MeasureTheory

namespace HeatFlow

/-- The actual deformed-GUE law, including the semicircle-addition witness,
its density bound, the canonical mean limit, and the almost-sure eigenvalue
limit for each choice of coupling. -/
theorem deformedGUESemicircleLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Conditional.DeformedGUESemicircleLaw P := by
  intro s hs A μ₀ hbound hweak X hX
  obtain ⟨M, hM⟩ := hbound
  obtain ⟨μ, hadd, hdensity, hmean⟩ := exists_meanDeformedGUE_semicircleAddition s hs A μ₀ M hM hweak
  exact ⟨μ, hadd, hdensity, hmean, ae_weakly_deformedGUE_eigenvalueMeasure
    finiteGaussianLipschitzConcentration P s A X hX (μ : Measure ℝ) hmean⟩

/-- Theorem 1.2 of arXiv:2608.05185v2. For every admissible coupling, both
limits hold on one full-probability event with the unique, deterministic
semicircle-addition witness, transformed by the stated affine map. -/
theorem theorem12 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (s : ℝ) (u c₀ : ℂ) (A : MatrixSequence) (μ₀ : ProbabilityMeasure ℝ)
    (bN : Size → ℂ) (b : ℂ) (Z₀ Z₁ : RandomMatrixSequence Ω) :
    Draft.theorem12Target P s u c₀ A μ₀ bN b Z₀ Z₁ :=
  Conditional.theorem12_of_deformedGUE_and_concentration P (deformedGUESemicircleLaw P)
    finiteGaussianLipschitzConcentration s u c₀ A μ₀ bN b Z₀ Z₁

end HeatFlow
