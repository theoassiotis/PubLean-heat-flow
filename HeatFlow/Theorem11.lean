module

public import HeatFlow.PlanarGaussianSourceTarget
public import HeatFlow.PlanarHeatZeroLimit

@[expose] public section
noncomputable section
open MeasureTheory
namespace HeatFlow

/-- Theorem1.1, Eqs.(6)-(7): both actual source convergences hold on one full-probability event,
with exactly the source law, whole-family independence and moving scalar shift. -/
theorem theorem11 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s s₀ : ℝ) (d κ₀ κ₁ : ℂ)
    (Y Z₀ Z₁ : RandomMatrixSequence Ω) (bN : Size → ℂ) (b : ℂ) :
    Draft.theorem11Target P s s₀ d κ₀ κ₁ Y Z₀ Z₁ bN b := by
  apply theorem11Target_of_variance_one_planar
  intro A c₀ c₁ hA hc₀ hc₁
  exact ae_planar_covarianceHeat_zeroMeasure_weakly P A c₀ c₁ hA hc₀ hc₁

end HeatFlow
