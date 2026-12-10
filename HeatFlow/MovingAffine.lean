module

public import HeatFlow.WeakConvergence
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace HeatFlow

private def affineEvaluation : (ℂ × ℂ) × ℂ → ℂ := fun x => x.1.1 + x.1.2 * x.2

private theorem continuous_affineEvaluation : Continuous affineEvaluation :=
  (continuous_fst.fst).add (continuous_fst.snd.mul continuous_snd)

private theorem dirac_prod_map_affine (a : ℂ × ℂ) (μ : ProbabilityMeasure ℂ) :
    ((diracProba a).prod μ).map affineEvaluation =
      μ.map (fun z => a.1 + a.2 * z) := by
  apply Subtype.ext
  change (Measure.map affineEvaluation ((Measure.dirac a).prod (μ : Measure ℂ))) = _
  rw [Measure.dirac_prod, Measure.map_map continuous_affineEvaluation.measurable
    measurable_prodMk_left]
  rfl

/-- Jointly moving translations/scales preserve weak convergence of probability laws. -/
theorem tendsto_probabilityMeasure_affine {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure ℂ} {ν : ProbabilityMeasure ℂ}
    (hμ : Tendsto μ l (𝓝 ν)) {b u : ι → ℂ} {b₀ u₀ : ℂ}
    (hb : Tendsto b l (𝓝 b₀)) (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun i => (μ i).map (fun z => b i + u i * z)) l
      (𝓝 (ν.map (fun z => b₀ + u₀ * z))) := by
  have hdirac : Tendsto (fun i => diracProba (b i, u i)) l
      (𝓝 (diracProba (b₀, u₀))) :=
    continuous_diracProba.continuousAt.tendsto.comp (hb.prodMk_nhds hu)
  have hprod : Tendsto (fun i => (diracProba (b i, u i)).prod (μ i)) l
      (𝓝 ((diracProba (b₀, u₀)).prod ν)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hdirac.prodMk_nhds hμ)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod
    continuous_affineEvaluation
  simpa only [dirac_prod_map_affine] using hmap

/-- The source's weak-measure convention supports moving complex affine maps. -/
theorem Weakly.moving_affine {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℂ} {ν : Measure ℂ}
    (hμ : Weakly l μ ν) (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (hν : IsProbabilityMeasure ν) {b u : ι → ℂ} {b₀ u₀ : ℂ}
    (hb : Tendsto b l (𝓝 b₀)) (hu : Tendsto u l (𝓝 u₀)) :
    Weakly l (fun i => (μ i).map (fun z => b i + u i * z))
      (ν.map (fun z => b₀ + u₀ * z)) := by
  let μp : ι → ProbabilityMeasure ℂ := fun i => ⟨μ i, hprob i⟩
  let νp : ProbabilityMeasure ℂ := ⟨ν, hν⟩
  have hp : Tendsto μp l (𝓝 νp) :=
    (weakly_iff_tendsto_probabilityMeasure l μp νp).mp hμ
  have hm := tendsto_probabilityMeasure_affine hp hb hu
  exact (weakly_iff_tendsto_probabilityMeasure l
    (fun i => (μp i).map (fun z => b i + u i * z))
    (νp.map (fun z => b₀ + u₀ * z))).mpr hm

/-- Moving translations preserve weak convergence of complex probability measures. -/
theorem Weakly.moving_translate {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℂ} {ν : Measure ℂ}
    (hμ : Weakly l μ ν) (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (hν : IsProbabilityMeasure ν) {b : ι → ℂ} {b₀ : ℂ}
    (hb : Tendsto b l (𝓝 b₀)) :
    Weakly l (fun i => HeatFlow.translate (b i) (μ i)) (HeatFlow.translate b₀ ν) := by
  simpa only [one_mul, HeatFlow.translate] using
    hμ.moving_affine hprob hν hb (tendsto_const_nhds (x := (1 : ℂ)))

/-- Moving affine embeddings of real probability laws, as used in Theorem 1.2. -/
theorem Weakly.moving_affineReal {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℝ} {ν : Measure ℝ}
    (hμ : Weakly l μ ν) (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (hν : IsProbabilityMeasure ν) {b u : ι → ℂ} {b₀ u₀ : ℂ}
    (hb : Tendsto b l (𝓝 b₀)) (hu : Tendsto u l (𝓝 u₀)) :
    Weakly l (fun i => HeatFlow.affineReal (b i) (u i) (μ i)) (HeatFlow.affineReal b₀ u₀ ν) := by
  have hpC (i : ι) : IsProbabilityMeasure ((μ i).map Complex.ofReal) := by
    have := hprob i
    infer_instance
  have hνC : IsProbabilityMeasure (ν.map Complex.ofReal) := by
    have := hν
    infer_instance
  have ht := (hμ.map Complex.continuous_ofReal).moving_affine hpC hνC hb hu
  have hmap (ρ : Measure ℝ) (bb uu : ℂ) :
      (ρ.map Complex.ofReal).map (fun z => bb + uu * z)  = HeatFlow.affineReal bb uu ρ := by
    rw [Measure.map_map
      (show Measurable (fun z : ℂ => bb + uu * z) from
        (continuous_const.add (continuous_const.mul continuous_id)).measurable)
      Complex.continuous_ofReal.measurable]
    rfl
  simp_rw [hmap] at ht
  exact ht

end HeatFlow
