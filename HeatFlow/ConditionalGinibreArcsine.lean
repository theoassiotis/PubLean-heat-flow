module

public import HeatFlow.Arcsine
public import HeatFlow.ConditionalGinibreInputs

/-!
The exact conditional Corollary 1.3 reduction with its integration measure
constructed explicitly: the arcsine probability on `[-3,3]`, embedded into ℂ.
The interval contains the standard semicircle support. The reduction assumes
moment transfer, convergence of the mean GUE laws, trace concentration and
the deterministic weighted extremality criterion.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Topology

namespace HeatFlow.Conditional

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact Corollary 1.3 target for the explicit paper-style arcsine
integration measure. All measure, compact-support, potential-continuity and
finite-integrability setup is discharged. The displayed four substantive
hypotheses include the weighted extremality criterion. -/
theorem corollary13_of_arcsine_inputs
    (P : Measure Ω) [IsProbabilityMeasure P] (G : RandomMatrixSequence Ω)
    (htransfer : GinibreHeatSecondMomentTransfer P G)
    (hmean : CanonicalGUEMeanSemicircleLimit)
    (hExp : CanonicalGUETraceExponentialEstimate (arcsineInterval 3))
    (hcriterion : WeightedZeroConvergenceCriterion (complexArcsineMeasure 3)
      (logPotential (semicircleMeasure 1)) ((semicircleMeasure 1).map Complex.ofReal)) :
    Draft.corollary13Target P G := by
  have := complexArcsineMeasure_probability 3 (by norm_num)
  exact corollary13_of_canonicalGUE_inputs P G (complexArcsineMeasure 3)
    (isCompact_arcsineInterval 3) (complexArcsineMeasure_compl_interval 3)
    htransfer hmean hExp hcriterion

end HeatFlow.Conditional
