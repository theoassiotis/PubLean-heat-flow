module

public import HeatFlow.WeakConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace HeatFlow

/-- For a fixed limit probability on a separable metrizable space, one countable
family of bounded continuous real tests characterizes weak convergence along every filter. -/
theorem exists_countable_weakTests {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (ν : ProbabilityMeasure X) :
    ∃ T : Set (BoundedContinuousFunction X ℝ), T.Countable ∧
      ∀ {ι : Type*} (l : Filter ι) (μ : ι → ProbabilityMeasure X),
        Weakly l (fun i => (μ i : Measure X)) (ν : Measure X) ↔
          ∀ f ∈ T, Tendsto (fun i => ∫ z, f z ∂(μ i : Measure X)) l
            (𝓝 (∫ z, f z ∂(ν : Measure X))) := by
  classical
  let test (f : BoundedContinuousFunction X ℝ) (μ : ProbabilityMeasure X) :=
    ∫ z, f z ∂(μ : Measure X)
  let F (f : BoundedContinuousFunction X ℝ) := comap (test f) (𝓝 (test f ν))
  have hnhds : 𝓝 ν = ⨅ f, F f := by
    apply le_antisymm
    · refine le_iInf fun f => ?_
      have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
        (tendsto_id : Tendsto (id : ProbabilityMeasure X → ProbabilityMeasure X) (𝓝 ν) (𝓝 ν))) f
      exact h.le_comap
    · have h : Tendsto (id : ProbabilityMeasure X → ProbabilityMeasure X) (⨅ f, F f) (𝓝 ν) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f =>
          tendsto_iff_comap.mpr (iInf_le F f)
      simpa only [Tendsto, map_id] using h
  obtain ⟨basis, hbasis⟩ := (𝓝 ν).exists_antitone_basis
  have hfinite (n : ℕ) : ∃ s : Finset (BoundedContinuousFunction X ℝ),
      basis n ∈ ⨅ f ∈ s, F f := by
    apply (mem_iInf_finite _).mp
    rw [← hnhds]
    exact hbasis.1.mem_iff.mpr ⟨n, trivial, Set.Subset.rfl⟩
  choose S hS using hfinite
  let T : Set (BoundedContinuousFunction X ℝ) := ⋃ n, (S n : Set _)
  have hcount : T.Countable := Set.countable_iUnion (fun n => (S n).finite_toSet.countable)
  have hsmall : (⨅ f ∈ T, F f) ≤ 𝓝 ν := by
    intro s hs
    obtain ⟨n, -, hsub⟩ := hbasis.1.mem_iff.mp hs
    have hn : (⨅ f ∈ T, F f) ≤ ⨅ f ∈ S n, F f := by
      refine le_iInf fun f => le_iInf fun hf => ?_
      exact iInf_le_of_le f (iInf_le_of_le (Set.mem_iUnion.mpr ⟨n, hf⟩) le_rfl)
    exact mem_of_superset (hn (hS n)) hsub
  refine ⟨T, hcount, fun l μ => ⟨fun h f _ => h f, ?_⟩⟩
  intro h
  apply (weakly_iff_tendsto_probabilityMeasure l μ ν).mpr
  refine (tendsto_iInf.mpr fun f => tendsto_iInf.mpr fun hf => ?_).mono_right hsmall
  exact tendsto_comap_iff.mpr (h f hf)

/-- Almost-everywhere convergence for each bounded continuous test gives
almost-everywhere weak convergence of the probability measures. -/
theorem ae_weakly_of_ae_tendsto_integral {X Ω ι : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Ω] (P : Measure Ω) (l : Filter ι) (μ : Ω → ι → Measure X) (ν : Measure X)
    (hμ : ∀ ω i, IsProbabilityMeasure (μ ω i)) (hν : IsProbabilityMeasure ν)
    (h : ∀ f : BoundedContinuousFunction X ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun i => ∫ z, f z ∂μ ω i) l (𝓝 (∫ z, f z ∂ν))) :
    ∀ᵐ ω ∂P, Weakly l (μ ω) ν := by
  let ν' : ProbabilityMeasure X := ⟨ν, hν⟩
  let μ' (ω : Ω) (i : ι) : ProbabilityMeasure X := ⟨μ ω i, hμ ω i⟩
  obtain ⟨T, hcount, hT⟩ := exists_countable_weakTests ν'
  have htests : ∀ᵐ ω ∂P, ∀ f ∈ T,
      Tendsto (fun i => ∫ z, f z ∂μ ω i) l (𝓝 (∫ z, f z ∂ν)) :=
    (ae_ball_iff hcount).mpr (fun f _ => h f)
  exact htests.mono fun ω hω => (hT l (μ' ω)).mpr hω

end HeatFlow
