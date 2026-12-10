module

public import OV.GaussianRankOneMoments
public import Mathlib.Probability.Independence.Integration

/-! # Almost-sure convergence of the rank-one terms in equation (8)

The Gaussian law and independence are sampling hypotheses. All centering,
moment estimates, and series convergence are proved from them. A uniform
bound of six suffices; no sharp entry-variance calculation is needed.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ComplexConjugate

namespace OV.MatrixModel

theorem centeredRankOne_entry_bound (v : ℕ → ℂ) (i j : ℕ) :
    ‖(centeredRankOne v).val i j‖ ^ 2 ≤ ‖v i‖ ^ 4 + ‖v j‖ ^ 4 + 2 := by
  have hd : ‖(if i = j then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
  have ht : ‖(centeredRankOne v).val i j‖ ≤ ‖v i‖ * ‖v j‖ + 1 := by
    change ‖v i * star (v j) - (if i = j then 1 else 0 : ℂ)‖ ≤ _
    exact (norm_sub_le _ _).trans (by
      simp only [norm_mul, norm_star]
      linarith)
  have ha := norm_nonneg (v i)
  have hb := norm_nonneg (v j)
  have hc := norm_nonneg ((centeredRankOne v).val i j)
  nlinarith [sq_nonneg (‖v i‖ ^ 2 - ‖v j‖ ^ 2), sq_nonneg (‖v i‖ * ‖v j‖ - 1)]

section RandomColumn

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → ℂ) (hm : ∀ i, Measurable (ξ i))
    (hlaw : ∀ i, μ.map (ξ i) = standardComplexGaussian)

include hm hlaw

omit [IsProbabilityMeasure μ] in
theorem integrable_gaussian_coordinate_norm_pow (i n : ℕ) :
    Integrable (fun s => ‖ξ i s‖ ^ (2 * n)) μ := by
  have h := integrable_standardComplexGaussian_norm_pow n
  rw [← hlaw i] at h
  exact h.comp_measurable (hm i)

omit [IsProbabilityMeasure μ] in
theorem integral_gaussian_coordinate_norm_pow (i n : ℕ) :
    ∫ s, ‖ξ i s‖ ^ (2 * n) ∂μ = (n.factorial : ℝ) := by
  rw [← integral_standardComplexGaussian_norm_pow n, ← hlaw i,
    integral_map (hm i).aemeasurable (by fun_prop)]

omit [IsProbabilityMeasure μ] in
theorem integral_gaussian_coordinate (i : ℕ) : ∫ s, ξ i s ∂μ = 0 := by
  rw [← integral_standardComplexGaussian_id, ← hlaw i,
    integral_map (hm i).aemeasurable (by fun_prop)]

theorem memLp_centeredRankOne_entry (i j : ℕ) :
    MemLp (fun s => (centeredRankOne (fun k => ξ k s)).val i j) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (by dsimp [centeredRankOne]; fun_prop)).mpr
  apply ((integrable_gaussian_coordinate_norm_pow μ ξ hm hlaw i 2).add
    (integrable_gaussian_coordinate_norm_pow μ ξ hm hlaw j 2) |>.add (integrable_const 2)).mono'
    (by dsimp [centeredRankOne]; fun_prop)
  exact Eventually.of_forall (fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact centeredRankOne_entry_bound _ i j)

theorem integral_centeredRankOne_entry_norm_sq_le (i j : ℕ) :
    ∫ s, ‖(centeredRankOne (fun k => ξ k s)).val i j‖ ^ 2 ∂μ ≤ 6 := by
  calc
    _ ≤ ∫ s, ‖ξ i s‖ ^ 4 + ‖ξ j s‖ ^ 4 + 2 ∂μ := by
      apply integral_mono
        ((memLp_two_iff_integrable_sq_norm (by dsimp [centeredRankOne]; fun_prop)).mp
          (memLp_centeredRankOne_entry μ ξ hm hlaw i j))
        (((integrable_gaussian_coordinate_norm_pow μ ξ hm hlaw i 2).add
          (integrable_gaussian_coordinate_norm_pow μ ξ hm hlaw j 2)).add (integrable_const 2))
      exact fun s => centeredRankOne_entry_bound _ i j
    _ = 6 := by
      have hpi : Integrable (fun s => ‖ξ i s‖ ^ 4) μ :=
        integrable_gaussian_coordinate_norm_pow μ ξ hm hlaw i 2
      have hpj : Integrable (fun s => ‖ξ j s‖ ^ 4) μ :=
        integrable_gaussian_coordinate_norm_pow μ ξ hm hlaw j 2
      have hsum : Integrable (fun s => ‖ξ i s‖ ^ 4 + ‖ξ j s‖ ^ 4) μ := hpi.add hpj
      rw [integral_add hsum (integrable_const 2), integral_add hpi hpj]
      have hi := integral_gaussian_coordinate_norm_pow μ ξ hm hlaw i 2
      have hj := integral_gaussian_coordinate_norm_pow μ ξ hm hlaw j 2
      norm_num at hi hj ⊢
      linarith

theorem integral_centeredRankOne_entry (hind : iIndepFun ξ μ) (i j : ℕ) :
    ∫ s, (centeredRankOne (fun k => ξ k s)).val i j ∂μ = 0 := by
  have hp := memLp_centeredRankOne_entry μ ξ hm hlaw i j
  by_cases hij : i = j
  · subst j
    have he (s : Ω) : (centeredRankOne (fun k => ξ k s)).val i i = ((‖ξ i s‖ ^ 2 : ℝ) : ℂ) - 1 := by
      simp only [centeredRankOne, ite_true]
      rw [show star (ξ i s) = conj (ξ i s) from rfl, Complex.mul_conj']
      norm_cast
    simp_rw [he]
    rw [integral_sub ((integrable_gaussian_coordinate_norm_pow μ ξ hm hlaw i 1).ofReal)
      (integrable_const 1), integral_complex_ofReal]
    have hi := integral_gaussian_coordinate_norm_pow μ ξ hm hlaw i 1
    norm_num at hi ⊢
    norm_cast
    linarith
  · have he (s : Ω) : (centeredRankOne (fun k => ξ k s)).val i j = ξ i s * star (ξ j s) := by
      simp [centeredRankOne, hij]
    simp_rw [he]
    have hh := (hind.indepFun hij).comp measurable_id (by fun_prop : Measurable (star : ℂ → ℂ))
    simp only [Function.comp_def, id_eq] at hh
    change ∫ s, (ξ i * (fun s => star (ξ j s))) s ∂μ = 0
    rw [hh.integral_mul_eq_mul_integral (hm i).aestronglyMeasurable (by fun_prop),
      integral_gaussian_coordinate μ ξ hm hlaw i, zero_mul]

end RandomColumn

/-- Both signs of equation (8) use this result, on one event for all entries.
Column independence and independent Gaussian coordinates within each column
are precisely the sampling assumptions on the family xi in the paper. -/
theorem ae_rankOneSeries_summable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℕ → ℝ)
    (ha : Summable (fun k => (a k) ^ 2)) (ξ : ℕ → Ω → ℕ → ℂ)
    (hm : ∀ k, Measurable (ξ k))
    (hcol : iIndepFun ξ μ) (hcoord : ∀ k, iIndepFun (fun i s => ξ k s i) μ)
    (hlaw : ∀ k i, μ.map (fun s => ξ k s i) = standardComplexGaussian) :
    ∀ᵐ s ∂μ, ∀ i j, Summable
      (fun k => (a k : ℂ) * (centeredRankOne (ξ k s)).val i j)
      (SummationFilter.conditional ℕ) := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  let Z : ℕ → Ω → ℂ := fun k s => (centeredRankOne (ξ k s)).val i j
  have hmeas (k : ℕ) : Measurable (Z k) := by
    dsimp [Z, centeredRankOne]
    have hmi := (measurable_pi_apply i).comp (hm k)
    have hmj := (measurable_pi_apply j).comp (hm k)
    fun_prop
  have hi : iIndepFun Z μ := by
    exact hcol.comp (fun _ v => (centeredRankOne v).val i j)
      (fun _ => by dsimp [centeredRankOne]; fun_prop)
  exact OV.Series.ae_summable_weighted_complex_of_norm μ a ha Z
    (fun k => (hmeas k).stronglyMeasurable) hi
    (fun k => memLp_centeredRankOne_entry μ (fun i s => ξ k s i)
      (fun i => (measurable_pi_apply i).comp (hm k)) (hlaw k) i j)
    (fun k => integral_centeredRankOne_entry μ (fun i s => ξ k s i)
      (fun i => (measurable_pi_apply i).comp (hm k)) (hlaw k) (hcoord k) i j)
    (fun k => integral_centeredRankOne_entry_norm_sq_le μ (fun i s => ξ k s i)
      (fun i => (measurable_pi_apply i).comp (hm k)) (hlaw k) i j)

theorem ae_rankOnePartial_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℕ → ℝ)
    (ha : Summable (fun k => (a k) ^ 2)) (ξ : ℕ → Ω → ℕ → ℂ)
    (hm : ∀ k, Measurable (ξ k))
    (hcol : iIndepFun ξ μ) (hcoord : ∀ k, iIndepFun (fun i s => ξ k s i) μ)
    (hlaw : ∀ k i, μ.map (fun s => ξ k s i) = standardComplexGaussian) :
    ∀ᵐ s ∂μ, ∀ i j, Tendsto (fun n => rankOnePartial a (fun k => ξ k s) n i j)
      atTop (𝓝 ((rankOneSeries a (fun k => ξ k s)).val i j)) := by
  filter_upwards [ae_rankOneSeries_summable μ a ha ξ hm hcol hcoord hlaw] with s hs
  exact fun i j => rankOnePartial_tendsto a (fun k => ξ k s) i j (hs i j)

end OV.MatrixModel
