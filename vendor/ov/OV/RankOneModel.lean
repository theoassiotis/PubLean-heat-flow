module

public import OV.MatrixRealisation
public import OV.UnitaryGaussian
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # The deterministic matrix expression in equation (8)

The series use the natural-order conditional summation filter. Square-summable
coefficients do not justify an unconditional scalar tsum of centered Gaussian
terms. Almost-sure convergence and identification of its Gaussian law remain
separate probability theorems.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace OV.MatrixModel

/-- Standard complex Gaussian convention E|xi|^2=1, obtained by scaling the
real-isotropic complex Gaussian (whose real and imaginary variances are one). -/
noncomputable def standardComplexGaussian : Measure ℂ :=
  (stdGaussian ℂ).map (fun z : ℂ => (Real.sqrt 2)⁻¹ • z)

instance standardComplexGaussian_probability : IsProbabilityMeasure standardComplexGaussian := by
  unfold standardComplexGaussian
  infer_instance

def centeredRankOne (v : ℕ → ℂ) : InfiniteHermitian :=
  ⟨fun i j => v i * star (v j) - if i = j then 1 else 0, by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp only [ite_true, star_sub, star_mul, star_star, star_one]
    · have hj : j ≠ i := Ne.symm h
      simp only [ite_eq_right h, ite_eq_right hj, star_mul, star_star, sub_zero]⟩

noncomputable def rankOneSeries (a : ℕ → ℝ) (ξ : ℕ → ℕ → ℂ) : InfiniteHermitian :=
  ⟨fun i j => ∑'[SummationFilter.conditional ℕ] k, (a k : ℂ) * (centeredRankOne (ξ k)).val i j, by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [tsum_star]
    apply tsum_congr
    intro k
    simp only [star_mul]
    rw [(centeredRankOne (ξ k)).property.apply]
    simp [mul_comm]⟩

theorem measurable_rankOneSeries (a : ℕ → ℝ) : Measurable (rankOneSeries a) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun ξ : ℕ → ℕ → ℂ =>
    ∑'[SummationFilter.conditional ℕ] k, (a k : ℂ) * (centeredRankOne (ξ k)).val i j)
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.tsum
  intro k
  dsimp [centeredRankOne]
  fun_prop

/-- Ordered partial sums, matching equation (8)'s intended order. -/
def rankOnePartial (a : ℕ → ℝ) (ξ : ℕ → ℕ → ℂ) (n : ℕ) (i j : ℕ) : ℂ :=
  ∑ k ∈ range n, (a k : ℂ) * (centeredRankOne (ξ k)).val i j

theorem rankOnePartial_tendsto (a : ℕ → ℝ) (ξ : ℕ → ℕ → ℂ) (i j : ℕ)
    (hs : Summable (fun k => (a k : ℂ) * (centeredRankOne (ξ k)).val i j)
      (SummationFilter.conditional ℕ)) :
    Tendsto (fun n => rankOnePartial a ξ n i j) atTop (𝓝 ((rankOneSeries a ξ).val i j)) := by
  have hh := hs.hasSum
  change Tendsto (fun s : Finset ℕ => ∑ k ∈ s, (a k : ℂ) * (centeredRankOne (ξ k)).val i j)
    (SummationFilter.conditional ℕ).filter (𝓝 ((rankOneSeries a ξ).val i j)) at hh
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hh
  exact hh

/-- The exact entry expression of equation (8). This is a deterministic
construction; Gaussian input laws and the a.s. convergence theorem are not
hidden fields of the definition. -/
noncomputable def equation8 (ω : Parameters) (G : InfiniteHermitian)
    (ξplus ξminus : ℕ → ℕ → ℂ) : InfiniteHermitian :=
  ⟨fun i j => (ω.gamma1 : ℂ) * (if i = j then 1 else 0) + (Real.sqrt ω.gamma2 : ℂ) * G.val i j +
    (rankOneSeries ω.pos ξplus).val i j - (rankOneSeries ω.neg ξminus).val i j, by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_sub, star_add, star_mul]
    rw [G.property.apply, (rankOneSeries ω.pos ξplus).property.apply,
      (rankOneSeries ω.neg ξminus).property.apply]
    have hγ : star (ω.gamma1 : ℂ) = (ω.gamma1 : ℂ) := by simp
    have hs : star (Real.sqrt ω.gamma2 : ℂ) = (Real.sqrt ω.gamma2 : ℂ) := by simp
    rw [hγ, hs]
    by_cases h : i = j
    · subst j
      simp only [ite_true, star_one]
      ring
    · have hj : j ≠ i := Ne.symm h
      simp only [ite_eq_right h, ite_eq_right hj, star_zero, zero_mul, mul_zero]
      ring⟩

theorem measurable_equation8 (ω : Parameters) :
    Measurable (fun s : InfiniteHermitian × ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) =>
      equation8 ω s.1 s.2.1 s.2.2) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hp : Measurable (fun s : InfiniteHermitian × ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) =>
      rankOneSeries ω.pos s.2.1) :=
    (measurable_rankOneSeries ω.pos).comp (by fun_prop)
  have hn : Measurable (fun s : InfiniteHermitian × ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) =>
      rankOneSeries ω.neg s.2.2) :=
    (measurable_rankOneSeries ω.neg).comp (by fun_prop)
  change Measurable (fun s : InfiniteHermitian × ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) =>
    (ω.gamma1 : ℂ) * (if i = j then 1 else 0) + (Real.sqrt ω.gamma2 : ℂ) * s.1.val i j +
      (rankOneSeries ω.pos s.2.1).val i j - (rankOneSeries ω.neg s.2.2).val i j)
  have hpe := (measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp hp))
  have hne := (measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp hn))
  have hge : Measurable (fun s : InfiniteHermitian × ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) =>
      s.1.val i j) := (measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst))
  exact ((measurable_const.add (measurable_const.mul hge)).add hpe).sub hne

end OV.MatrixModel
