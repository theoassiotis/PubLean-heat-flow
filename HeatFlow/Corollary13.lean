module

public import HeatFlow.GinibreBoundaryKernel
public import HeatFlow.WeightedIntervalZeroConvergence

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace HeatFlow

/-- Corollary 1.3 from arXiv:2608.05185v2, with the exact Ginibre input
and arbitrary coupling across sizes. -/
theorem corollary13 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : RandomMatrixSequence Ω) :
    Draft.corollary13Target P G := by
  have hs : ∀ᵐ x ∂semicircleMeasure 1, x ∈ (semicircleMeasure 1).support :=
    (semicircleMeasure 1).support_mem_ae
  have hI : ∀ᵐ x ∂semicircleMeasure 1, x ∈ Icc (-2 : ℝ) 2 := by
    simpa only [support_semicircleMeasure 1 zero_lt_one, Real.sqrt_one, mul_one] using hs
  exact Conditional.corollary13_of_interval_weighted_zero_criterion P G
    (weightedZeroConvergenceCriterion_complexArcsine 2 (by norm_num) (semicircleMeasure 1) hI
      (continuous_logPotential_semicircle 1 zero_lt_one))

end HeatFlow
