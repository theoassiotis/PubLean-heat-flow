module

public import HeatFlow.WeakConvergence

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace HeatFlow

/-- A continuous embedding with a continuous left inverse reflects weak convergence.
No finiteness or probability assumption is required by this bounded-test argument. -/
theorem weakly_map_iff_of_leftInverse {ι X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {μ : ι → Measure X} {ν : Measure X}
    {g : X → Y} {r : Y → X} (hg : Continuous g) (hr : Continuous r)
    (hleft : Function.LeftInverse r g) :
    Weakly l (fun i => (μ i).map g) (ν.map g) ↔ Weakly l μ ν := by
  constructor
  · intro h
    have hm := h.map hr
    have heq : r ∘ g = id := funext hleft
    simpa only [Measure.map_map hr.measurable hg.measurable, heq, Measure.map_id] using hm
  · intro h
    exact h.map hg

/-- Real weak convergence agrees exactly with weak convergence after complex embedding. -/
theorem weakly_ofReal_iff {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℝ} {ν : Measure ℝ} :
    Weakly l (fun i => (μ i).map Complex.ofReal) (ν.map Complex.ofReal) ↔ Weakly l μ ν :=
  weakly_map_iff_of_leftInverse Complex.continuous_ofReal Complex.continuous_re
    (fun _ => Complex.ofReal_re _)

/-- Affine real-line laws reflect weak convergence when their complex scale is nonzero. -/
theorem weakly_affineReal_iff {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℝ} {ν : Measure ℝ} (b u : ℂ) (hu : u ≠ 0) :
    Weakly l (fun i => affineReal b u (μ i)) (affineReal b u ν) ↔ Weakly l μ ν := by
  apply weakly_map_iff_of_leftInverse (r := fun z : ℂ => ((z - b) / u).re)
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
    (Complex.continuous_re.comp ((continuous_id.sub continuous_const).div_const u))
  intro x
  change (((b + u * (x : ℂ)) - b) / u).re = x
  simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hu, Complex.ofReal_re]

end HeatFlow
