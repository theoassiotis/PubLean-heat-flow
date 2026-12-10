module

public import HeatFlow.RTransformExistence
public import HeatFlow.SemicircleRTransform

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace HeatFlow

/-- Semicircle addition to the point mass at zero gives the
canonical semicircle probability. -/
theorem semicircleAddition_dirac_zero (s : ℝ) (hs : 0 < s) :
    SemicircleAddition (Measure.dirac (0 : ℝ)) s (semicircleMeasure s) := by
  have hdirac : IsCompact (Measure.dirac (0 : ℝ)).support := by
    apply (isCompact_singleton (x := (0 : ℝ))).of_isClosed_subset Measure.isClosed_support
    exact Measure.support_subset_of_isClosed isClosed_singleton (by simp)
  have hsc : IsCompact (semicircleMeasure s).support := by
    rw [support_semicircleMeasure s hs]
    exact isCompact_Icc
  refine ⟨hdirac, hsc, (fun _ => 0), (fun w => (s : ℂ) * w),
    hasRTransform_dirac_zero, hasRTransform_semicircle s hs, ?_⟩
  exact Eventually.of_forall fun w => (zero_add ((s : ℂ) * w)).symm

/-- The exact semicircle addition relation has precisely the canonical
probability witness for point-mass input and positive variance. -/
theorem existsUnique_probability_semicircleAddition_dirac_zero (s : ℝ) (hs : 0 < s) :
    ∃! μ : ProbabilityMeasure ℝ, SemicircleAddition (Measure.dirac (0 : ℝ)) s (μ : Measure ℝ) := by
  refine ⟨⟨semicircleMeasure s, semicircleMeasure_probability s hs⟩,
    semicircleAddition_dirac_zero s hs, ?_⟩
  intro μ hμ
  apply ProbabilityMeasure.toMeasure_injective
  change (μ : Measure ℝ) = semicircleMeasure s
  let : IsProbabilityMeasure (semicircleMeasure s) := semicircleMeasure_probability s hs
  exact hμ.probability_unique (semicircleAddition_dirac_zero s hs)

end HeatFlow
