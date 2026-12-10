module

public import OV.MatrixClassification
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Unitary invariance passes to almost-sure matrix limits -/

@[expose] public section

open Matrix MeasureTheory Filter
open scoped Topology

namespace OV.MatrixModel

theorem unitarilyInvariant_of_tendsto {N : ℕ}
    (μn : ℕ → ProbabilityMeasure (Hermitian N)) (μ : ProbabilityMeasure (Hermitian N))
    (hc : Tendsto μn atTop (𝓝 μ)) (hi : ∀ n, UnitarilyInvariant (μn n : Measure (Hermitian N))) :
    UnitarilyInvariant (μ : Measure (Hermitian N)) := by
  intro U
  have hU : Continuous (conjugate U) :=
    (continuous_conjugate N).comp (continuous_const.prodMk continuous_id)
  have h := ((ProbabilityMeasure.continuous_map hU).tendsto μ).comp hc
  have he : (fun n => (μn n).map (conjugate U)) = μn := by
    funext n
    exact ProbabilityMeasure.toMeasure_injective (hi n U)
  change Tendsto (fun n => (μn n).map (conjugate U)) atTop (𝓝 (μ.map (conjugate U))) at h
  rw [he] at h
  exact congrArg (fun q : ProbabilityMeasure (Hermitian N) => (q : Measure (Hermitian N)))
    (tendsto_nhds_unique h hc)

theorem unitarilyInvariant_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
    (Fn : ℕ → Ω → Hermitian N) (F : Ω → Hermitian N)
    (hm : ∀ n, Measurable (Fn n)) (hF : Measurable F)
    (hc : ∀ᵐ s ∂μ, Tendsto (fun n => Fn n s) atTop (𝓝 (F s)))
    (hi : ∀ n, UnitarilyInvariant (μ.map (Fn n))) :
    UnitarilyInvariant (μ.map F) := by
  exact unitarilyInvariant_of_tendsto (fun n => ⟨μ.map (Fn n), inferInstance⟩)
    ⟨μ.map F, inferInstance⟩
    (tendstoInDistribution_of_ae_tendsto (fun n => (hm n).aemeasurable) hF.aemeasurable hc).tendsto hi

end OV.MatrixModel
