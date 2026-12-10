module

public import HeatFlow.PolynomialHermite
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open Polynomial
open scoped BigOperators

namespace HeatFlow

private def quadraticExponentialCoefficient {K : Type*} [Field K] (a b : K) (n : ℕ) : K :=
  ∑ j ∈ Finset.range (n / 2 + 1),
    (a ^ (n - 2 * j) / (Nat.factorial (n - 2 * j) : K)) * (b ^ j / (Nat.factorial j : K))

private def quadraticExponentialFiber (n : ℕ) :
    Fin (n / 2 + 1) ≃ {p : ℕ × ℕ // p.1 + 2 * p.2 ∈ ({n} : Set ℕ)} where
  toFun j := ⟨(n - 2 * j, j), by
    have hj := j.isLt
    simp only [Set.mem_singleton_iff]
    omega⟩
  invFun p := ⟨p.val.2, by
    have hp := p.property
    simp only [Set.mem_singleton_iff] at hp
    omega⟩
  left_inv j := Fin.ext rfl
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    have hp := p.property
    simp only [Set.mem_singleton_iff] at hp
    dsimp
    omega

private theorem hasSum_quadraticExponentialCoefficient {K : Type*} [RCLike K] (a b : K) :
    HasSum (quadraticExponentialCoefficient a b) (NormedSpace.exp (a + b)) := by
  let f (i : ℕ) := a ^ i / (Nat.factorial i : K)
  let g (j : ℕ) := b ^ j / (Nat.factorial j : K)
  have hf : HasSum f (NormedSpace.exp a) := NormedSpace.expSeries_div_hasSum_exp a
  have hg : HasSum g (NormedSpace.exp b) := NormedSpace.expSeries_div_hasSum_exp b
  have hab := hf.mul hg (summable_mul_of_summable_norm
    (NormedSpace.norm_expSeries_div_summable a) (NormedSpace.norm_expSeries_div_summable b))
  rw [← NormedSpace.exp_add] at hab
  have h := hab.tsum_fiberwise (fun p : ℕ × ℕ => p.1 + 2 * p.2)
  convert h using 1
  funext n
  change quadraticExponentialCoefficient a b n =
    ∑' p : {p : ℕ × ℕ // p.1 + 2 * p.2 ∈ ({n} : Set ℕ)}, f p.val.1 * g p.val.2
  rw [← (quadraticExponentialFiber n).tsum_eq, tsum_fintype, quadraticExponentialCoefficient,
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The bivariate exponential coefficients are the normalized finite heat Hermites. -/
private theorem normalized_heatHermite_eval (N : Size) (c z : ℂ) (n : ℕ) :
    (heatHermite N c n).eval z / (Nat.factorial n : ℂ) =
      quadraticExponentialCoefficient z (-c / (2 * (N : ℕ) : ℂ)) n := by
  unfold heatHermite heat quadraticExponentialCoefficient
  rw [natDegree_X_pow, eval_finsetSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : 2 * j ≤ n := by
    simp only [Finset.mem_range] at hj
    omega
  have hn := congrArg (fun k : ℕ => (k : ℂ)) (Nat.factorial_mul_descFactorial hj')
  push_cast at hn
  rw [iterate_derivative_X_pow_eq_C_mul, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_X]
  rw [← hn]
  have hk : (Nat.factorial j : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hrem : (Nat.factorial (n - 2 * j) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 2 * j)
  have hd : (n.descFactorial (2 * j) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.descFactorial_pos.mpr hj')
  field_simp

private theorem heatHermite_generating_coefficient (N : Size) (c z w : ℂ) (n : ℕ) :
    (heatHermite N c n).eval z / (Nat.factorial n : ℂ) * w ^ n =
      quadraticExponentialCoefficient (z * w) ((-c / (2 * (N : ℕ) : ℂ)) * w ^ 2) n := by
  rw [normalized_heatHermite_eval, quadraticExponentialCoefficient, quadraticExponentialCoefficient,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : 2 * j ≤ n := by
    simp only [Finset.mem_range] at hj
    omega
  have hw : w ^ n = w ^ (n - 2 * j) * (w ^ 2) ^ j := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hj']
  rw [hw]
  simp only [mul_pow]
  ring

/-- Exponential generating series in the paper's exact heat normalization. -/
theorem hasSum_heatHermite_exponentialGenerating (N : Size) (c z w : ℂ) :
    HasSum (fun n => ((heatHermite N c n).eval z / (Nat.factorial n : ℂ)) * w ^ n)
      (Complex.exp (z * w + (-c / (2 * (N : ℕ) : ℂ)) * w ^ 2)) := by
  rw [Complex.exp_eq_exp_ℂ]
  simpa only [heatHermite_generating_coefficient] using
    hasSum_quadraticExponentialCoefficient (z * w) ((-c / (2 * (N : ℕ) : ℂ)) * w ^ 2)


/-- Absolute uniform partial-sum estimate used to dominate the circular Gaussian
integrals of squared generating functions. -/
theorem norm_sum_heatHermite_exponentialGenerating_le (N : Size) (c z w : ℂ) (m : ℕ) :
    ‖∑ n ∈ Finset.range m, ((heatHermite N c n).eval z / (Nat.factorial n : ℂ)) * w ^ n‖ ≤
      Real.exp (‖z * w‖ + ‖(-c / (2 * (N : ℕ) : ℂ)) * w ^ 2‖) := by
  let a := z * w
  let b := (-c / (2 * (N : ℕ) : ℂ)) * w ^ 2
  have h (n : ℕ) : ‖quadraticExponentialCoefficient a b n‖ ≤
      quadraticExponentialCoefficient ‖a‖ ‖b‖ n := by
    unfold quadraticExponentialCoefficient
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    exact le_rfl
  have hsum := hasSum_quadraticExponentialCoefficient ‖a‖ ‖b‖
  rw [← Real.exp_eq_exp_ℝ] at hsum
  rw [← hsum.tsum_eq]
  calc
    _ = ‖∑ n ∈ Finset.range m, quadraticExponentialCoefficient a b n‖ := by simp only [heatHermite_generating_coefficient, a, b]
    _ ≤ ∑ n ∈ Finset.range m, ‖quadraticExponentialCoefficient a b n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range m, quadraticExponentialCoefficient ‖a‖ ‖b‖ n :=
      Finset.sum_le_sum fun n _ => h n
    _ ≤ _ := hsum.summable.sum_le_tsum _ fun n _ => by
      unfold quadraticExponentialCoefficient
      positivity

end HeatFlow
