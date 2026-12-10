module

public import HeatFlow.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace HeatFlow

/-- The real-test definition is exactly Mathlib's weak topology on probabilities. -/
theorem weakly_iff_tendsto_probabilityMeasure {ι X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (l : Filter ι) (μ : ι → ProbabilityMeasure X) (ν : ProbabilityMeasure X) :
    Weakly l (fun i => (μ i : Measure X)) (ν : Measure X) ↔ Tendsto μ l (𝓝 ν) := by
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.symm

/-- Continuous pushforwards preserve the weak convergence definition. -/
theorem Weakly.map {ι X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {μ : ι → Measure X} {ν : Measure X}
    (h : Weakly l μ ν) {g : X → Y} (hg : Continuous g) :
    Weakly l (fun i => (μ i).map g) (ν.map g) := by
  intro f
  simp_rw [integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact h (f.compContinuous ⟨g, hg⟩)

/-- Fixed complex affine maps preserve weak convergence. -/
theorem Weakly.affine {ι : Type*} {l : Filter ι} {μ : ι → Measure ℂ} {ν : Measure ℂ}
    (h : Weakly l μ ν) (b u : ℂ) :
    Weakly l (fun i => (μ i).map (fun z => b + u * z))
      (ν.map (fun z => b + u * z)) :=
  h.map (continuous_const.add (continuous_const.mul continuous_id))

/-- The source's complex translation notation agrees with weak pushforward transport. -/
theorem Weakly.translate {ι : Type*} {l : Filter ι} {μ : ι → Measure ℂ} {ν : Measure ℂ}
    (h : Weakly l μ ν) (b : ℂ) :
    Weakly l (fun i => translate b (μ i)) (translate b ν) :=
  h.map (continuous_const.add continuous_id)

/-- Real laws can be embedded in their fixed affine line in the complex plane. -/
theorem Weakly.affineReal {ι : Type*} {l : Filter ι} {μ : ι → Measure ℝ} {ν : Measure ℝ}
    (h : Weakly l μ ν) (b u : ℂ) :
    Weakly l (fun i => affineReal b u (μ i)) (affineReal b u ν) :=
  h.map (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))

end HeatFlow
