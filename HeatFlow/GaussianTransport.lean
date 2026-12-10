module

public import HeatFlow.GaussianIntegrability

/-! Transport of the Gaussian matrix law along a measure-preserving map. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace HeatFlow

private theorem integral_comp_measurePreserving {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {f : Ω → Ω'} (hf : MeasurePreserving f P Q) (g : Ω' → ℂ) (hg : Measurable g) :
    (∫ ω, g (f ω) ∂P) = ∫ ω', g ω' ∂Q := by
  rw [← hf.map_eq, integral_map (μ := P) (f := g) hf.measurable.aemeasurable hg.aestronglyMeasurable]

/-- Pull back a Gaussian matrix along a measure-preserving map, with every covariance intact. -/
theorem EllipticGaussian.comp_measurePreserving {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : Size} {s : ℝ} {c : ℂ} {X : Ω' → Mat N} {f : Ω → Ω'}
    (h : EllipticGaussian Q N s c X) (hf : MeasurePreserving f P Q) :
    EllipticGaussian P N s c (X ∘ f) where
  measurable := h.measurable.comp hf.measurable
  jointly_real_gaussian := by
    rw [← Measure.map_map h.measurable hf.measurable, hf.map_eq]
    exact h.jointly_real_gaussian
  centered i j := by
    change (∫ ω, X (f ω) i j ∂P) = 0
    rw [integral_comp_measurePreserving hf (fun ω' => X ω' i j) h.measurable.eval_matrix]
    exact h.centered i j
  covariance i j k l := by
    change (∫ ω, X (f ω) i j * star (X (f ω) k l) ∂P) = _
    rw [integral_comp_measurePreserving hf
      (fun ω' => X ω' i j * star (X ω' k l))
      (h.measurable.eval_matrix.mul
        (Complex.continuous_conj.measurable.comp h.measurable.eval_matrix))]
    exact h.covariance i j k l
  pseudocovariance i j k l := by
    change (∫ ω, X (f ω) i j * X (f ω) k l ∂P) = _
    rw [integral_comp_measurePreserving hf
      (fun ω' => X ω' i j * X ω' k l)
      (h.measurable.eval_matrix.mul h.measurable.eval_matrix)]
    exact h.pseudocovariance i j k l

end HeatFlow
