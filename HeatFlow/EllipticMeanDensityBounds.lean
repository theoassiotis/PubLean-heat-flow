module

public import HeatFlow.HeatHermiteMehler
public import HeatFlow.EllipticPolynomialEnsembleDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Polynomial
open scoped NNReal BigOperators

namespace HeatFlow

/-- The diagonal spectral kernel divided by the matrix size and
expressed relative to planar Lebesgue measure. -/
def ellipticMeanSpectrumDensity (N : Size) (c z : ℂ) : ℝ :=
  (∑ n ∈ Finset.range (N : ℕ), ‖(heatHermite N c n).eval z‖ ^ 2 / ellipticHermiteNormSq N n) *
    ((Real.pi * Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ *
      Real.exp (-(N : ℝ) * ellipticScalarQuadratic 1 c 0 z))

theorem continuous_ellipticMeanSpectrumDensity (N : Size) (c : ℂ) :
    Continuous (ellipticMeanSpectrumDensity N c) := by
  unfold ellipticMeanSpectrumDensity
  have h := continuous_ellipticScalarQuadratic 1 c 0
  fun_prop

theorem ellipticMeanSpectrumDensity_nonneg (N : Size) (c z : ℂ) :
    0 ≤ ellipticMeanSpectrumDensity N c z := by
  unfold ellipticMeanSpectrumDensity
  refine mul_nonneg (Finset.sum_nonneg fun k _ =>
    div_nonneg (sq_nonneg _) (ellipticHermiteNormSq_pos N k).le) ?_
  positivity

/-- Exponent of the diagonal Mehler series at a fractional cutoff. -/
def ellipticMehlerExponent (c z : ℂ) (t : ℝ) : ℝ :=
  t * (‖z‖ ^ 2 - t * (star c * z ^ 2).re) / (1 - ‖c‖ ^ 2 * t ^ 2)

theorem ellipticMehlerExponent_one (c z : ℂ) :
    ellipticMehlerExponent c z 1 = ellipticScalarQuadratic 1 c 0 z := by
  simp [ellipticMehlerExponent, ellipticScalarQuadratic]

/-- Every fractional kernel estimate retains its full exponential rate. -/
theorem ellipticMeanSpectrumDensity_le_tilt (N : Size) (c z : ℂ) (hc : ‖c‖ < 1)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (ht1 : t ≤ 1) :
    ellipticMeanSpectrumDensity N c z ≤
      ((Real.pi * Real.sqrt (1 - ‖c‖ ^ 2) *
        Real.sqrt (1 - ‖c‖ ^ 2 * (t : ℝ) ^ 2))⁻¹) *
      Real.exp ((N : ℝ) *
        (ellipticMehlerExponent c z t - ellipticScalarQuadratic 1 c 0 z - Real.log t)) := by
  let h (n : ℕ) := ‖(heatHermite N c n).eval z‖ ^ 2 / ellipticHermiteNormSq N n
  have hh (n : ℕ) : 0 ≤ h n := div_nonneg (sq_nonneg _) (ellipticHermiteNormSq_pos N n).le
  have htR : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  have htN : 0 < (t : ℝ) ^ (N : ℕ) := pow_pos ht _
  have hsmall : ‖c‖ * (t : ℝ) < 1 :=
    (mul_le_of_le_one_right (norm_nonneg c) htR).trans_lt hc
  have hd : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hd' : 0 < 1 - ‖c‖ ^ 2 * (t : ℝ) ^ 2 := by
    have h0 : 0 ≤ ‖c‖ * (t : ℝ) := by positivity
    nlinarith [sq_lt_sq' (by linarith : -(1 : ℝ) < ‖c‖ * (t : ℝ)) hsmall]
  have hm : HasSum (fun n : ℕ => (t : ℝ) ^ n * h n)
      ((Real.sqrt (1 - ‖c‖ ^ 2 * (t : ℝ) ^ 2))⁻¹ *
        Real.exp ((N : ℝ) * ellipticMehlerExponent c z t)) := by
    have hm := hasSum_heatHermite_mehler N c z t ht1 hc
    have hs (n : ℕ) : (t : ℝ) ^ n * h n =
        (t : ℝ) ^ n * (N : ℝ) ^ n / (n.factorial : ℝ) *
          ‖(heatHermite N c n).eval z‖ ^ 2 := by
      unfold h ellipticHermiteNormSq
      rw [div_div_eq_mul_div]
      ring
    simpa only [hs, ellipticMehlerExponent, mul_div_assoc, mul_assoc] using hm
  have hk : (t : ℝ) ^ (N : ℕ) * (∑ n ∈ Finset.range (N : ℕ), h n) ≤
      ((Real.sqrt (1 - ‖c‖ ^ 2 * (t : ℝ) ^ 2))⁻¹ *
        Real.exp ((N : ℝ) * ellipticMehlerExponent c z t)) := by
    rw [Finset.mul_sum, ← hm.tsum_eq]
    calc
      _ ≤ ∑ n ∈ Finset.range (N : ℕ), (t : ℝ) ^ n * h n := by
        apply Finset.sum_le_sum
        intro n hn
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one ht.le htR (Nat.le_of_lt (Finset.mem_range.mp hn))) (hh n)
      _ ≤ _ := hm.summable.sum_le_tsum (Finset.range (N : ℕ))
        (fun n _ => mul_nonneg (by positivity) (hh n))
  have he :
      ((t : ℝ) ^ (N : ℕ))⁻¹ = Real.exp (-(N : ℝ) * Real.log t) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log ht]
  have hw : 0 ≤ (Real.pi * Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ *
      Real.exp (-(N : ℝ) * ellipticScalarQuadratic 1 c 0 z) := by positivity
  have hK : (∑ n ∈ Finset.range (N : ℕ), h n) ≤
      ((Real.sqrt (1 - ‖c‖ ^ 2 * (t : ℝ) ^ 2))⁻¹ *
        Real.exp ((N : ℝ) * ellipticMehlerExponent c z t)) / (t : ℝ) ^ (N : ℕ) :=
    (le_div_iff₀ htN).2 (by rwa [mul_comm (∑ n ∈ Finset.range (N : ℕ), h n)])
  have hb := mul_le_mul_of_nonneg_right hK hw
  change ellipticMeanSpectrumDensity N c z ≤ _ at hb
  refine hb.trans_eq ?_
  rw [div_eq_mul_inv, he]
  calc
    _ = ((Real.sqrt (1 - ‖c‖ ^ 2 * (t : ℝ) ^ 2))⁻¹ *
          (Real.pi * Real.sqrt (1 - ‖c‖ ^ 2))⁻¹) *
          (Real.exp ((N : ℝ) * ellipticMehlerExponent c z t) *
            Real.exp (-(N : ℝ) * Real.log t) *
            Real.exp (-(N : ℝ) * ellipticScalarQuadratic 1 c 0 z)) := by ac_rfl
    _ = _ := by
      rw [← mul_inv_rev, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

/-- The mean density is everywhere bounded by the uniform ellipse density. -/
theorem ellipticMeanSpectrumDensity_le_ellipseDensity (N : Size) (c z : ℂ) (hc : ‖c‖ < 1) :
    ellipticMeanSpectrumDensity N c z ≤ (Real.pi * (1 - ‖c‖ ^ 2))⁻¹ := by
  have h := ellipticMeanSpectrumDensity_le_tilt N c z hc 1 (by positivity) le_rfl
  have hd : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  simp only [NNReal.coe_one, one_pow, mul_one, ellipticMehlerExponent_one, Real.log_one,
    sub_self, mul_zero, Real.exp_zero] at h
  rwa [mul_assoc, ← pow_two, Real.sq_sqrt hd] at h

end HeatFlow
