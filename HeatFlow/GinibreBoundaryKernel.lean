module

public import HeatFlow.GUEBoundaryCharpolyMoment
public import HeatFlow.GUEBoundaryMehler
public import HeatFlow.GaussianMatrixHeatTransfer
public import HeatFlow.LogPotentialCutoff

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Topology

namespace HeatFlow

/-- The exact uniform weighted canonical determinant estimate on the complete
closed support of the variance-one semicircle. -/
theorem uniformGUEWeightedBound_semicircle_interval :
    Conditional.UniformGUEWeightedBound (arcsineInterval 2)
      (logPotential (semicircleMeasure 1)) := by
  intro ε hε
  filter_upwards [eventually_weighted_boundary_hermite_kernel_le_exp ε hε] with N hN z hz
  rw [GUESecondMoment_eq_hermite_kernel]
  exact hN z hz

namespace Conditional

/-- The exact Corollary 1.3 after receiving the deterministic
weighted zero criterion on `[-2,2]`. The second-moment step uses the finite
Hermite kernel on the actual canonical GUE law. -/
theorem corollary13_of_interval_weighted_zero_criterion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : RandomMatrixSequence Ω)
    (hcriterion : WeightedZeroConvergenceCriterion (complexArcsineMeasure 2)
      (logPotential (semicircleMeasure 1)) ((semicircleMeasure 1).map Complex.ofReal)) :
    Draft.corollary13Target P G := by
  have : IsProbabilityMeasure (complexArcsineMeasure 2) :=
    complexArcsineMeasure_probability 2 (by norm_num)
  exact corollary13_of_three_inputs P G (complexArcsineMeasure 2)
    (isCompact_arcsineInterval 2) (complexArcsineMeasure_compl_interval 2)
    (logPotential (semicircleMeasure 1))
    (continuous_logPotential_semicircle 1 zero_lt_one).continuousOn
    (ginibreHeatSecondMomentTransfer P G) uniformGUEWeightedBound_semicircle_interval hcriterion

end Conditional
end HeatFlow
