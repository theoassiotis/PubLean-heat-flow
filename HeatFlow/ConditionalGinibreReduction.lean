module

public import HeatFlow.GaussianMatrixHeatTransfer
public import HeatFlow.GaussianLipschitzConcentration
public import HeatFlow.ConditionalGinibreArcsine

@[expose] public section
noncomputable section
open MeasureTheory

namespace HeatFlow.Conditional

/-- The exact corollary with the Gaussian moment transfer supplied. The three analytic hypotheses are explicit in the theorem type.
 -/
theorem corollary13_of_three_analytic_inputs
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : RandomMatrixSequence Ω)
    (hmean : CanonicalGUEMeanSemicircleLimit)
    (hExp : CanonicalGUETraceExponentialEstimate (arcsineInterval 3))
    (hcriterion : WeightedZeroConvergenceCriterion (complexArcsineMeasure 3)
      (logPotential (semicircleMeasure 1)) ((semicircleMeasure 1).map Complex.ofReal)) :
    Draft.corollary13Target P G :=
  corollary13_of_arcsine_inputs P G (ginibreHeatSecondMomentTransfer P G)
    hmean hExp hcriterion

/-- Equivalently, the actual-space trace estimate is supplied by the named
sharp finite-dimensional Gaussian concentration input. That input is not proved here. -/
theorem corollary13_of_mean_concentration_extremality
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : RandomMatrixSequence Ω)
    (hmean : CanonicalGUEMeanSemicircleLimit)
    (hGaussian : FiniteGaussianLipschitzConcentration)
    (hcriterion : WeightedZeroConvergenceCriterion (complexArcsineMeasure 3)
      (logPotential (semicircleMeasure 1)) ((semicircleMeasure 1).map Complex.ofReal)) :
    Draft.corollary13Target P G :=
  corollary13_of_three_analytic_inputs P G hmean
    (canonicalGUETraceExponentialEstimate_of_gaussian_concentration hGaussian _) hcriterion

end HeatFlow.Conditional
