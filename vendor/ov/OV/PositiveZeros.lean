module

public import OV.RenormalizedPolynomials
public import OV.CubicContinuity

/-! # Remark 2.7: nonnegative reciprocal roots and the positive LP subclass -/

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV
namespace Tuple

theorem neg_eq_zero_of_nonneg {N : ℕ} (x : Tuple N) (hx : ∀ i, 0 ≤ x.x i) : x.neg = 0 := by
  funext i
  unfold neg
  split_ifs with h
  · exact max_eq_right (neg_nonpos.mpr (hx _))
  · rfl

theorem sum_pos_of_nonneg {N : ℕ} (x : Tuple N) (hx : ∀ i, 0 ≤ x.x i) :
    (∑ i : Fin N, x.pos i) = x.sum := by
  simp only [pos_fin, max_eq_left (hx _), Tuple.sum]

theorem partial_pos_le_sum {N : ℕ} (x : Tuple N) (hx : ∀ i, 0 ≤ x.x i) (r : ℕ) :
    (∑ i ∈ range r, x.pos i) ≤ x.sum := by
  have h := padded_sum_le (N := N) x.pos x.pos_nonneg (fun i hi => x.pos_of_ge hi) r
  rw [← Fin.sum_univ_eq_sum_range (fun i => x.pos i) N, x.sum_pos_of_nonneg hx] at h
  exact h

theorem pos_rank_le_sum {N : ℕ} (x : Tuple N) (hx : ∀ i, 0 ≤ x.x i) (i : ℕ) :
    ((i : ℝ) + 1) * x.pos i ≤ x.sum := by
  calc
    _ = ∑ _j ∈ range (i + 1), x.pos i := by simp
    _ ≤ ∑ j ∈ range (i + 1), x.pos j := by
      apply Finset.sum_le_sum
      intro j hj
      exact x.pos_ordered (by have := mem_range.mp hj; omega)
    _ ≤ _ := x.partial_pos_le_sum hx _

theorem pos_sq_tsum_of_nonneg {N : ℕ} (x : Tuple N) (hx : ∀ i, 0 ≤ x.x i) :
    (∑' i, (x.pos i) ^ 2) = x.sumSq := by
  rw [x.pos_sq_tsum]
  have h := x.sumSq_split
  simpa only [x.neg_eq_zero_of_nonneg hx, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero] using h

end Tuple

/-- An l1 rank bound makes the squares uniformly summable. -/
theorem rank_l2_tendsto {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {C : ℝ}
    (ha0 : ∀ n i, 0 ≤ a n i) (_hC : 0 ≤ C)
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hb : ∀ᶠ n in atTop, ∀ i : ℕ, ((i : ℝ) + 1) * a n i ≤ C) :
    Tendsto (fun n => ∑' i, (a n i) ^ 2) atTop (𝓝 (∑' i, (b i) ^ 2)) := by
  let u (i : ℕ) := C ^ 2 / ((i : ℝ) + 1) ^ 2
  have hu : Summable u := by
    have h := ((Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)).mul_left (C ^ 2)
    have habs (i : ℕ) : |(i : ℝ) + 1| = (i : ℝ) + 1 := abs_of_nonneg (by positivity)
    simpa only [u, habs, mul_one_div, Real.rpow_two] using h
  apply tendsto_tsum_of_dominated_convergence hu (fun i => (ha i).pow 2)
  filter_upwards [hb] with n hn i
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hs := pow_le_pow_left₀ (mul_nonneg hi.le (ha0 n i)) (hn i) 2
  dsimp [u]
  rw [le_div_iff₀ (sq_pos_of_pos hi)]
  nlinarith [hs]

/-- The parameter restrictions asserted in Remark 2.7 follow from positivity
and the O-V conditions. -/
theorem Conditions.positive_parameters {x : (N : ℕ) → Tuple N} {ω : Parameters}
    (h : Conditions x ω) (hx : ∀ n i, 0 ≤ (x n).x i) :
    ω.neg = 0 ∧ Summable ω.pos ∧ (∑' i, ω.pos i) ≤ ω.gamma1 ∧ ω.gamma2 = 0 := by
  have hn : ω.neg = 0 := by
    funext i
    apply tendsto_nhds_unique (h.2.1 i)
    simpa only [Tuple.neg_eq_zero_of_nonneg _ (hx _), Pi.zero_apply] using
      (tendsto_const_nhds (x := (0 : ℝ)))
  have hpartial (r : ℕ) : (∑ i ∈ range r, ω.pos i) ≤ ω.gamma1 :=
    le_of_tendsto_of_tendsto (tendsto_finsetSum _ (fun i _ => h.1 i)) h.2.2.1
      (.of_forall fun n => (x n).partial_pos_le_sum (hx n) r)
  have hs : Summable ω.pos := summable_of_sum_range_le ω.pos_nonneg hpartial
  have hsum : (∑' i, ω.pos i) ≤ ω.gamma1 :=
    le_of_tendsto hs.hasSum.tendsto_sum_nat (.of_forall hpartial)
  have hγ : 0 ≤ ω.gamma1 := (tsum_nonneg ω.pos_nonneg).trans hsum
  have hb : ∀ᶠ n in atTop, ∀ i : ℕ, ((i : ℝ) + 1) * (x n).pos i ≤ ω.gamma1 + 1 := by
    filter_upwards [h.2.2.1.eventually_le_const (lt_add_one _)] with n hn i
    exact ((x n).pos_rank_le_sum (hx n) i).trans hn
  have ht := rank_l2_tendsto (fun n => (x n).pos_nonneg) (by linarith : 0 ≤ ω.gamma1 + 1) h.1 hb
  have ht' : Tendsto (fun n => (x n).sumSq) atTop (𝓝 (∑' i, (ω.pos i) ^ 2)) := by
    simpa only [Tuple.pos_sq_tsum_of_nonneg _ (hx _)] using ht
  have hd := tendsto_nhds_unique h.2.2.2 ht'
  refine ⟨hn, hs, hsum, ?_⟩
  simp only [Parameters.gamma2, hd, hn, Pi.zero_apply,
    zero_pow (by decide : 2 ≠ 0), tsum_zero, sub_self]

/-- Extract the linear exponential from an absolutely convergent ordinary product. -/
theorem canonicalProduct_eq_ordinaryProduct {a : ℕ → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (ha : Summable a) (z : ℂ) :
    canonicalProduct a z = (∏' i, (1 - z * (a i : ℂ))) *
      Complex.exp (z * (↑(∑' i, a i) : ℂ)) := by
  have hnorm : Summable (fun i => ‖-(z * (a i : ℂ))‖) := by
    simpa only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ha0 _)] using ha.mul_left ‖z‖
  have hm : Multipliable (fun i => 1 - z * (a i : ℂ)) := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hnorm
  have hs : HasSum (fun i => (a i : ℂ)) (↑(∑' i, a i) : ℂ) :=
    Complex.hasSum_ofReal.mpr ha.hasSum
  have hp := hm.hasProd.mul (hs.mul_left z).cexp
  simpa only [canonicalProduct, factor, Function.comp_def] using hp.tprod_eq

/-- The ordinary-product formula (7), with the remaining linear exponential. -/
theorem E_eq_ordinaryProduct (ω : Parameters) (hn : ω.neg = 0) (hγ : ω.gamma2 = 0)
    (hs : Summable ω.pos) (z : ℂ) :
    E ω z = Complex.exp (((-ω.gamma1 + ∑' i, ω.pos i : ℝ) : ℂ) * z) *
      (∏' i, (1 - z * (ω.pos i : ℂ))) := by
  rw [E, hn, hγ, canonicalProduct_eq_ordinaryProduct ω.pos_nonneg hs]
  simp only [Pi.zero_apply, neg_zero, canonicalProduct, Complex.ofReal_zero, mul_zero,
    factor_zero, tprod_one, zero_div, zero_mul, sub_zero, mul_one]
  rw [Complex.ofReal_add, Complex.ofReal_neg]
  have he : (-((ω.gamma1 : ℂ)) + ↑(∑' i, ω.pos i)) * z =
      -(ω.gamma1 : ℂ) * z + z * ↑(∑' i, ω.pos i) := by ring
  rw [he, Complex.exp_add]
  ring

/-- **Remark 2.7**: positive-root limits have gamma2=0, summable positive
coordinates, the correct trace inequality, and the simpler product (7). -/
theorem remark_2_7 {x : (N : ℕ) → Tuple N} {ω : Parameters} (h : Conditions x ω)
    (hx : ∀ n i, 0 ≤ (x n).x i) :
    ω.neg = 0 ∧ Summable ω.pos ∧ (∑' i, ω.pos i) ≤ ω.gamma1 ∧ ω.gamma2 = 0 ∧
      ∀ z : ℂ, E ω z = Complex.exp (((-ω.gamma1 + ∑' i, ω.pos i : ℝ) : ℂ) * z) *
        (∏' i, (1 - z * (ω.pos i : ℂ))) := by
  obtain ⟨hn, hs, ht, hγ⟩ := h.positive_parameters hx
  exact ⟨hn, hs, ht, hγ, E_eq_ordinaryProduct ω hn hγ hs⟩

end OV
