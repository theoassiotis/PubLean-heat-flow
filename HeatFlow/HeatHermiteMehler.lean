module

public import HeatFlow.MehlerGaussianParseval
public import HeatFlow.MehlerGaussianIntegral
public import HeatFlow.PlanarQuadraticCompletion
public import HeatFlow.EllipticPolynomialEnsemble
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open Polynomial
open scoped NNReal BigOperators

namespace HeatFlow

/-- Full diagonal Mehler series in the normalization and parameter range of Eq. (26). -/
theorem hasSum_heatHermite_mehler (N : Size) (c z : ℂ) (ℓ : ℝ≥0)
    (hℓ : ℓ ≤ 1) (hc : ‖c‖ < 1) :
    HasSum (fun n : ℕ => (ℓ : ℝ) ^ n * (N : ℝ) ^ n / (n.factorial : ℝ) *
        ‖(heatHermite N c n).eval z‖ ^ 2)
      ((Real.sqrt (1 - ‖c‖ ^ 2 * (ℓ : ℝ) ^ 2))⁻¹ *
        Real.exp ((N : ℝ) * (ℓ : ℝ) *
          (‖z‖ ^ 2 - (ℓ : ℝ) * (star c * z ^ 2).re) /
            (1 - ‖c‖ ^ 2 * (ℓ : ℝ) ^ 2))) := by
  by_cases hz : ℓ = 0
  · subst ℓ
    have h := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
    have he (n : ℕ) : (0 : ℝ) ^ n * (N : ℝ) ^ n / (n.factorial : ℝ) *
        ‖(heatHermite N c n).eval z‖ ^ 2 = if n = 0 then 1 else 0 := by
      by_cases hn : n = 0
      · subst n
        simp
      · simp [zero_pow hn, hn]
    simpa only [NNReal.coe_zero, he, zero_pow (by decide : 2 ≠ 0), mul_zero,
      sub_zero, zero_mul, zero_div, Real.sqrt_one, inv_one, Real.exp_zero, one_mul] using h
  let ρ : ℝ≥0 := (N : ℝ≥0) * ℓ
  have hℓpos : 0 < (ℓ : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hz)
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.pos
  have hρ : 0 < (ρ : ℝ) := mul_pos hN hℓpos
  have hℓr : (ℓ : ℝ) ≤ 1 := by exact_mod_cast hℓ
  have hsmall : (ρ : ℝ) * ‖c‖ < (N : ℝ) := by
    change (N : ℝ) * (ℓ : ℝ) * ‖c‖ < (N : ℝ)
    rw [mul_assoc]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left ((mul_le_of_le_one_left (norm_nonneg c) hℓr).trans_lt hc) hN
  have h := hasSum_heatHermite_sq_eq_circularGaussianIntegral N c z ρ hρ hsmall
  rw [(circularGaussian_mehler_pos N c z ℓ hℓpos hℓ hc).2] at h
  convert h using 1
  funext n
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [norm_div, Complex.norm_natCast, ρ, NNReal.coe_mul]
  change _ = (‖(heatHermite N c n).eval z‖ / (n.factorial : ℝ)) ^ 2 *
    (n.factorial : ℝ) * ((N : ℝ) * (ℓ : ℝ)) ^ n
  rw [mul_pow]
  field_simp

/-- The infinite diagonal series bounds every finite diagonal kernel at variance one. -/
theorem sum_heatHermite_diagonal_le_mehler (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (z : ℂ) (m : ℕ) :
    (∑ n ∈ Finset.range m, ‖(heatHermite N c n).eval z‖ ^ 2 / ellipticHermiteNormSq N n) ≤
        (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ *
          Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c 0 z) := by
  have h := hasSum_heatHermite_mehler N c z 1 le_rfl hc
  simp only [NNReal.coe_one, one_pow, one_mul, mul_one, mul_div_assoc] at h
  have hterm (n : ℕ) :
      ‖(heatHermite N c n).eval z‖ ^ 2 / ellipticHermiteNormSq N n =
        (N : ℝ) ^ n / (n.factorial : ℝ) * ‖(heatHermite N c n).eval z‖ ^ 2 := by
    unfold ellipticHermiteNormSq
    rw [div_div_eq_mul_div]
    ring
  simp only [hterm, ellipticScalarQuadratic, one_pow, sub_zero, one_mul]
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum (Finset.range m) (fun n hn => by positivity)

end HeatFlow
