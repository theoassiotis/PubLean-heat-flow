module

public import HeatFlow.ConditionalGinibre
public import HeatFlow.GUERegularizedDeterminant

/-!
An exact Corollary 1.3 reduction with explicit probabilistic inputs.
The uniform determinant bound in this reduction is derived from convergence
of the actual canonical GUE mean laws and an actual regularized-trace
exponential estimate. Together with moment transfer and deterministic weighted
extremality, these are FOUR explicit hypotheses, not proved source results.
No unconditional main-theorem claim is made.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace HeatFlow.Conditional

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The deterministic zero Hermitian source for the canonical GUE model. -/
def zeroHermitianSource (N : Size) : OV.MatrixModel.Hermitian (N : ℕ) :=
  ⟨0, by simp⟩

/-- The canonical GUE mean-law semicircle limit used as a hypothesis. These are the
actual constructed real probability laws, on their size-dependent OV spaces. -/
def CanonicalGUEMeanSemicircleLimit : Prop :=
  Weakly atTop (fun N : Size =>
    (meanDeformedGUELaw N 1 (zeroHermitianSource N) : Measure ℝ)) (semicircleMeasure 1)

/-- The concentration hypothesis on the actual regularized trace,
centered at its actual expectation under the canonical OV GUE law. -/
def CanonicalGUETraceExponentialEstimate (K : Set ℂ) : Prop :=
  ∀ (N : Size) (T : ℝ), 0 ≤ T → ∀ z ∈ K,
    (∫ H, Real.exp (2 * hermitianRegularizedLogTrace T z
        (deformedFiniteGUE N (zeroHermitianSource N) 1 H))
          ∂OV.MatrixModel.gaussianHermitianLaw (N : ℕ)) ≤
      Real.exp (2 * (∫ H, hermitianRegularizedLogTrace T z
        (deformedFiniteGUE N (zeroHermitianSource N) 1 H)
          ∂OV.MatrixModel.gaussianHermitianLaw (N : ℕ)) + 2 * Real.exp (2 * T))

/-- The determinant quantity in the uniform estimate is exactly the canonical
GUE second moment multiplied by the source's semicircle potential weight. -/
theorem weightedGUECharpolyExpectation_zero_source (N : Size) (z : ℂ) :
    weightedGUECharpolyExpectation N (zeroHermitianSource N) 1 (semicircleMeasure 1) z =
      GUESecondMoment N z *
        Real.exp (-2 * ((N : ℕ) : ℝ) * logPotential (semicircleMeasure 1) z) := by
  simp only [weightedGUECharpolyExpectation, deformedFiniteGUE, zeroHermitianSource,
    zero_add, integral_mul_const]
  rfl

/-- The weighted GUE bound is derived conditionally from the actual canonical mean-law limit and
actual trace exponential estimate. Compact support, density domination, finite
moments, and all integration prerequisites are supplied by checked theorems. -/
theorem uniformGUEWeightedBound_of_canonical_inputs
    (K : Set ℂ) (hK : IsCompact K) (hmean : CanonicalGUEMeanSemicircleLimit)
    (hExp : CanonicalGUETraceExponentialEstimate K) :
    UniformGUEWeightedBound K (logPotential (semicircleMeasure 1)) := by
  have hsupport : IsCompact (semicircleMeasure 1).support := by
    rw [support_semicircleMeasure 1 zero_lt_one]
    exact isCompact_Icc
  have hsource (N : Size) : operatorNorm N (zeroHermitianSource N).val ^ 2 ≤ 0 := by
    simp [zeroHermitianSource, operatorNorm]
  have hdensity : semicircleMeasure 1 ≤ ENNReal.ofReal (1 / Real.pi) • (volume : Measure ℝ) := by
    simpa only [Real.sqrt_one, mul_one] using semicircleMeasure_le_smul_volume 1 zero_lt_one
  intro ε hε
  have hraw := eventually_weightedGUECharpolyExpectation_le_exp zeroHermitianSource 1
    (by norm_num) 0 hsource (semicircleMeasure 1) hsupport (1 / Real.pi) (by positivity)
    hdensity hmean K hK (by
      intro N T hT z hz
      simpa only [mul_one] using hExp N T hT z hz) (ε / 2) (by positivity)
  filter_upwards [hraw] with N hN z hz
  rw [← weightedGUECharpolyExpectation_zero_source N z]
  refine (hN z hz).trans_eq ?_
  congr 1
  ring

/-- Exact Corollary 1.3 target under four explicit source inputs:
Ginibre-to-GUE second-moment transfer, canonical mean-GUE semicircle convergence,
actual regularized-trace concentration, and deterministic weighted extremality.
The semicircle potential continuity and all finite analytic premises are proved.
The four inputs remain visible in the exported type.
-/
theorem corollary13_of_canonicalGUE_inputs
    (P : Measure Ω) [IsProbabilityMeasure P] (G : RandomMatrixSequence Ω)
    (α : Measure ℂ) [IsProbabilityMeasure α] {K : Set ℂ} (hK : IsCompact K)
    (hsupport : α Kᶜ = 0)
    (htransfer : GinibreHeatSecondMomentTransfer P G)
    (hmean : CanonicalGUEMeanSemicircleLimit)
    (hExp : CanonicalGUETraceExponentialEstimate K)
    (hcriterion : WeightedZeroConvergenceCriterion α (logPotential (semicircleMeasure 1))
      ((semicircleMeasure 1).map Complex.ofReal)) :
    Draft.corollary13Target P G :=
  corollary13_of_three_inputs P G α hK hsupport (logPotential (semicircleMeasure 1))
    (continuous_logPotential_semicircle 1 zero_lt_one).continuousOn htransfer
    (uniformGUEWeightedBound_of_canonical_inputs K hK hmean hExp) hcriterion

end HeatFlow.Conditional
