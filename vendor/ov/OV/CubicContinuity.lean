module

public import OV.ParameterFunctions
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Lemma 5.3: coordinate convergence implies l3 convergence -/

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

/-- Nonnegativity controls the difference by the larger of the two coordinates. -/
theorem rank_sub_sq_le {a b C : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (i : ℕ)
    (ha : ((i : ℝ) + 1) * a ^ 2 ≤ C) (hb : ((i : ℝ) + 1) * b ^ 2 ≤ C) :
    ((i : ℝ) + 1) * (a - b) ^ 2 ≤ C := by
  have hi : 0 ≤ (i : ℝ) + 1 := by positivity
  rcases le_total a b with h | h
  · exact (mul_le_mul_of_nonneg_left (by nlinarith : (a - b) ^ 2 ≤ b ^ 2) hi).trans hb
  · exact (mul_le_mul_of_nonneg_left (by nlinarith : (a - b) ^ 2 ≤ a ^ 2) hi).trans ha

/-- A common ordered square bound supplies a summable majorant for cubic differences. -/
theorem rank_l3_tendsto {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha0 : ∀ n i, 0 ≤ a n i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hbound : ∀ᶠ n in atTop, ∀ i : ℕ, ((i : ℝ) + 1) * (a n i) ^ 2 ≤ C)
    (hb : ∀ i : ℕ, ((i : ℝ) + 1) * (b i) ^ 2 ≤ C) :
    Tendsto (fun n => ∑' i, |a n i - b i| ^ 3) atTop (𝓝 0) := by
  let u (i : ℕ) := C ^ (3 / 2 : ℝ) / ((i : ℝ) + 1) ^ (3 / 2 : ℝ)
  have hu : Summable u := by
    have h := ((Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)).mul_left
      (C ^ (3 / 2 : ℝ))
    have habs (i : ℕ) : |(i : ℝ) + 1| = (i : ℝ) + 1 := abs_of_nonneg (by positivity)
    simpa only [u, habs, mul_one_div] using h
  have hlim (i : ℕ) : Tendsto (fun n => |a n i - b i| ^ 3) atTop (𝓝 (0 : ℝ)) := by
    simpa using ((ha i).sub_const (b i)).abs.pow 3
  have hdom : ∀ᶠ n in atTop, ∀ i, ‖|a n i - b i| ^ 3‖ ≤ u i := by
    filter_upwards [hbound] with n hn i
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact cube_le_rank_majorant hC i (rank_sub_sq_le (ha0 n i) (hb0 i) i (hn i) (hb i))
  simpa using tendsto_tsum_of_dominated_convergence hu hlim hdom

/-- **Lemma 5.3**, in fact allowing gamma1 to vary as well. -/
theorem lemma_5_3 {ω : ℕ → Parameters} {ν : Parameters} (h : Tendsto ω atTop (𝓝 ν)) :
    Tendsto (fun n => ∑' i, |(ω n).pos i - ν.pos i| ^ 3) atTop (𝓝 0) ∧
      Tendsto (fun n => ∑' i, |(ω n).neg i - ν.neg i| ^ 3) atTop (𝓝 0) := by
  have hδ := (Parameters.continuous_delta.tendsto ν).comp h
  have hb := hδ.eventually_le_const (lt_add_one ν.delta)
  have hC : 0 ≤ ν.delta + 1 := by linarith [ν.delta_nonneg]
  constructor
  · apply rank_l3_tendsto hC (fun n => (ω n).pos_nonneg) ν.pos_nonneg
      (fun i => ((Parameters.continuous_pos i).tendsto ν).comp h) _
      (fun i => (ν.pos_rank_sq_le i).trans (by linarith))
    filter_upwards [hb] with n hn i
    exact ((ω n).pos_rank_sq_le i).trans hn
  · apply rank_l3_tendsto hC (fun n => (ω n).neg_nonneg) ν.neg_nonneg
      (fun i => ((Parameters.continuous_neg i).tendsto ν).comp h) _
      (fun i => (ν.neg_rank_sq_le i).trans (by linarith))
    filter_upwards [hb] with n hn i
    exact ((ω n).neg_rank_sq_le i).trans hn

end OV
