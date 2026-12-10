module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section
noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Function

namespace HeatFlow

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {ι : Type*} [Countable ι]

/-- Measurable values prescribed in disjoint measurable chart images can be
realized by one measurable function on the ambient space. -/
theorem exists_measurable_of_disjoint_chart_ranges {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] {chart : ∀ i, A i → X}
    (hc : ∀ i, MeasurableEmbedding (chart i))
    (hd : Pairwise (Disjoint on fun i => range (chart i))) (y₀ : Y)
    {value : ∀ i, A i → Y} (hv : ∀ i, Measurable (value i)) :
    ∃ f : X → Y, Measurable f ∧ ∀ i p, f (chart i p) = value i p := by
  let t (i : ι) := range (chart i)
  let g (i : ι) : t i → Y := value i ∘ rangeSplitting (chart i)
  have hg (i : ι) : Measurable (g i) := (hv i).comp (hc i).measurable_rangeSplitting
  have ht (i : ι) : MeasurableSet (t i) := (hc i).measurableSet_range
  have hcompat (i j : ι) (x : X) (hi : x ∈ t i) (hj : x ∈ t j) :
      g i ⟨x, hi⟩ = g j ⟨x, hj⟩ := by
    by_cases h : i = j
    · subst j
      rfl
    · exact False.elim (Set.disjoint_left.mp (hd h) hi hj)
  let u := ⋃ i, t i
  let h : u → Y := iUnionLift t g hcompat u Subset.rfl
  have hh : Measurable h := measurable_iUnionLift hcompat Subset.rfl ht hg
  let f := Function.extend ((↑) : u → X) h (fun _ => y₀)
  have hu : MeasurableSet u := MeasurableSet.iUnion ht
  refine ⟨f, (MeasurableEmbedding.subtype_coe hu).measurable_extend hh measurable_const, ?_⟩
  intro i p
  let x : u := ⟨chart i p, mem_iUnion.mpr ⟨i, mem_range_self p⟩⟩
  change f x.val = value i p
  rw [show f x.val = h x from Subtype.coe_injective.extend_apply _ _ _]
  change iUnionLift t g hcompat u Subset.rfl x = value i p
  rw [iUnionLift_of_mem x (show x.val ∈ t i from mem_range_self p)]
  change value i (rangeSplitting (chart i) ⟨chart i p, mem_range_self p⟩) = value i p
  rw [(hc i).injective (apply_rangeSplitting (chart i) ⟨chart i p, mem_range_self p⟩)]

/-- For disjoint chart pieces of a probability space, a common reference
measure in the chart integrals is normalized by its total mass. -/
theorem map_eq_normalize_of_chart_lintegral [Fintype ι] {μ : Measure X}
    [IsProbabilityMeasure μ] {ν : Measure Y} {piece : ι → Set X}
    (hp : ∀ i, MeasurableSet (piece i)) (hd : Pairwise (Disjoint on piece))
    (hcover : ∀ᵐ x ∂μ, x ∈ ⋃ i, piece i) (a : ι → ℝ≥0∞) {f : X → Y}
    (hf : Measurable f)
    (hi : ∀ i (g : Y → ℝ≥0∞), Measurable g →
      (∫⁻ x in piece i, g (f x) ∂μ) = a i * ∫⁻ y, g y ∂ν) :
    μ.map f = (ν univ)⁻¹ • ν := by
  have hh (g : Y → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ y, g y ∂μ.map f) = (∑ i, a i) * ∫⁻ y, g y ∂ν := by
    rw [lintegral_map hg hf, ← Measure.restrict_eq_self_of_ae_mem hcover,
      lintegral_iUnion hp hd, tsum_fintype]
    simp_rw [hi _ g hg, Finset.sum_mul]
  have ha : (∑ i, a i) * ν univ = 1 := by
    simpa using (hh (fun _ => 1) measurable_const).symm
  have ha' : (∑ i, a i) = (ν univ)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left ha
  apply Measure.ext_of_lintegral
  intro g hg
  rw [hh g hg, ha', lintegral_smul_measure]
  rfl

end HeatFlow
