module

public import HeatFlow.HeatHermiteGeneratingFunction
public import HeatFlow.GaussianPolynomialNorm
public import HeatFlow.GaussianCircularDensity
public import HeatFlow.SchurUpperVolume
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open MeasureTheory Polynomial Filter
open scoped BigOperators ENNReal NNReal Topology

namespace HeatFlow

private theorem integrable_circularGaussian_realExp_quadratic_majorant
    (ρ : ℝ≥0) (hρ : 0 < (ρ : ℝ)) (a b : ℝ) (hb : b < (ρ : ℝ)⁻¹) :
    Integrable (fun w : ℂ => Real.exp (a * ‖w‖ + b * ‖w‖ ^ 2)) (circularGaussian ρ) := by
  let ε := ((ρ : ℝ)⁻¹ - b) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let C := a ^ 2 / (4 * ε)
  rw [circularGaussian_density ρ hρ, integrable_withDensity_iff_integrable_smul'
    (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine ((integrable_exp_neg_mul_complex_norm_sq ε hε).const_mul
    ((Real.pi * (ρ : ℝ))⁻¹ * Real.exp C)).mono' ?_ ?_
  · fun_prop
  · filter_upwards with w
    have hd : 0 ≤ (Real.pi * (ρ : ℝ))⁻¹ := by positivity
    have hquad : a * ‖w‖ ≤ ε * ‖w‖ ^ 2 + C := by
      dsimp only [C]
      have h' : a * ‖w‖ - ε * ‖w‖ ^ 2 ≤ a ^ 2 / (4 * ε) := by
        apply (le_div_iff₀ (by positivity : 0 < 4 * ε)).2
        nlinarith [sq_nonneg (2 * ε * ‖w‖ - a)]
      linarith
    simp only [ENNReal.toReal_ofReal (mul_nonneg hd (Real.exp_pos _).le), smul_eq_mul,
      Real.norm_eq_abs, mul_assoc, ← Real.exp_add]
    rw [abs_of_nonneg (mul_nonneg hd (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ hd
    apply Real.exp_le_exp.mpr
    calc
      _ = a * ‖w‖ - 2 * ε * ‖w‖ ^ 2 := by dsimp [ε]; ring
      _ ≤ _ := by linarith

private def mehlerTaylorPolynomial (N : Size) (c z : ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range m, monomial n ((heatHermite N c n).eval z / (Nat.factorial n : ℂ))

private theorem eval_mehlerTaylorPolynomial (N : Size) (c z w : ℂ) (m : ℕ) :
    (mehlerTaylorPolynomial N c z m).eval w =
      ∑ n ∈ Finset.range m, ((heatHermite N c n).eval z / (Nat.factorial n : ℂ)) * w ^ n := by
  simp only [mehlerTaylorPolynomial, eval_finsetSum, eval_monomial]

private theorem coeff_mehlerTaylorPolynomial (N : Size) (c z : ℂ) {m n : ℕ} (hn : n < m) :
    (mehlerTaylorPolynomial N c z m).coeff n = (heatHermite N c n).eval z / (Nat.factorial n : ℂ) := by
  simp only [mehlerTaylorPolynomial, finsetSum_coeff, coeff_monomial_apply,
    Finset.sum_ite_eq', Finset.mem_range.mpr hn, ite_eq_left]

private theorem natDegree_mehlerTaylorPolynomial (N : Size) (c z : ℂ) {m : ℕ} (hm : 0 < m) :
    (mehlerTaylorPolynomial N c z m).natDegree < m := by
  apply lt_of_le_of_lt (b := m - 1) _ (by omega)
  unfold mehlerTaylorPolynomial
  refine (natDegree_sum_le _ _).trans ?_
  apply Finset.sup_le
  intro n hn
  exact (natDegree_monomial_le _).trans (by simp only [Finset.mem_range] at hn; omega)

private theorem integral_mehlerTaylorPolynomial (N : Size) (c z : ℂ) (ρ : ℝ≥0) (m : ℕ) :
    (∫ w, ‖(mehlerTaylorPolynomial N c z m).eval w‖ ^ 2 ∂circularGaussian ρ) =
      ∑ n ∈ Finset.range m,
        ‖(heatHermite N c n).eval z / (Nat.factorial n : ℂ)‖ ^ 2 *
          (Nat.factorial n : ℝ) * (ρ : ℝ) ^ n := by
  by_cases hm : m = 0
  · simp [hm, mehlerTaylorPolynomial]
  rw [integral_circularGaussian_polynomial_norm_sq_range ρ _ m
    (natDegree_mehlerTaylorPolynomial N c z (Nat.pos_of_ne_zero hm))]
  exact Finset.sum_congr rfl fun n hn => by
    rw [coeff_mehlerTaylorPolynomial N c z (Finset.mem_range.mp hn)]

/-- Exact circular Gaussian Parseval for the full heat-Hermite generating function. -/
theorem hasSum_heatHermite_sq_eq_circularGaussianIntegral (N : Size) (c z : ℂ)
    (ρ : ℝ≥0) (hρ : 0 < (ρ : ℝ)) (hsmall : (ρ : ℝ) * ‖c‖ < (N : ℝ)) :
    HasSum (fun n =>
        ‖(heatHermite N c n).eval z / (Nat.factorial n : ℂ)‖ ^ 2 *
          (Nat.factorial n : ℝ) * (ρ : ℝ) ^ n)
      (∫ w, ‖Complex.exp (z * w + (-c / (2 * (N : ℕ) : ℂ)) * w ^ 2)‖ ^ 2
        ∂circularGaussian ρ) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr
  simp_rw [← integral_mehlerTaylorPolynomial N c z ρ]
  let a := 2 * ‖z‖
  let b := ‖c‖ / (N : ℝ)
  let majorant (w : ℂ) := Real.exp (a * ‖w‖ + b * ‖w‖ ^ 2)
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.pos
  have hb : b < (ρ : ℝ)⁻¹ := by
    dsimp [b]
    apply (div_lt_iff₀ hN).2
    rw [← div_eq_inv_mul]
    exact (lt_div_iff₀ hρ).2 (by simpa [mul_comm] using hsmall)
  have hmajorant := integrable_circularGaussian_realExp_quadratic_majorant ρ hρ a b hb
  refine tendsto_integral_of_dominated_convergence majorant ?_ hmajorant ?_ ?_
  · intro n
    fun_prop
  · intro n
    filter_upwards with w
    have h := norm_sum_heatHermite_exponentialGenerating_le N c z w n
    rw [← eval_mehlerTaylorPolynomial] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
    rw [sq, ← Real.exp_add, norm_mul z, norm_mul (-c / (2 * (N : ℕ) : ℂ)), norm_pow,
      norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    dsimp [majorant, a, b]
    congr 1
    ring
  · filter_upwards with w
    have h := (hasSum_heatHermite_exponentialGenerating N c z w).tendsto_sum_nat
    simp_rw [← eval_mehlerTaylorPolynomial N c z w] at h
    exact h.norm.pow 2

end HeatFlow
