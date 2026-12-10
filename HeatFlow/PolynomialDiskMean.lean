module

public import HeatFlow.PolynomialCircleMean
public import HeatFlow.ComplexDiskIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact normalized monic disk mean lower bound of Lemma 2.3, Eq. (23). -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Real Set Metric
open scoped Topology

namespace HeatFlow

/-- Elementary radial logarithmic integral, with the endpoint at zero treated continuously. -/
theorem integral_radial_mul_log (R : ℝ) (hR : 0 < R) :
    (∫ r in Ioo 0 R, r * Real.log r) = R ^ 2 * Real.log R / 2 - R ^ 2 / 4 := by
  let F : ℝ → ℝ := fun r => r * (r * Real.log r) / 2 - r ^ 2 / 4
  have hcont : Continuous F :=
    ((continuous_id.mul Real.continuous_mul_log).div_const 2).sub ((continuous_id.pow 2).div_const 4)
  have hderiv (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt F (r * Real.log r) r := by
    have hh := (((hasDerivAt_id r).mul (Real.hasDerivAt_mul_log hr.1.ne')).div_const 2).sub
      ((hasDerivAt_pow 2 r).div_const 4)
    have hh' : HasDerivAt F
        ((1 * (r * Real.log r) + r * (Real.log r + 1)) / 2 - (2 : ℝ) * r ^ (2 - 1) / 4) r := hh
    convert hh' using 1; ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hcont.continuousOn hderiv
    (Real.continuous_mul_log.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo] at hh
  simpa only [F, zero_mul, zero_pow (by omega : 2 ≠ 0), zero_div, sub_zero] using hh.trans (by ring)

/-- The exact normalized area lower bound for every monic degree-N polynomial.
The disk is the actual planar open ball and integration uses complex Lebesgue area. -/
theorem diskAverage_polynomialLogPotential_ge (N : Size) {p : Polynomial ℂ}
    (hp : p.Monic) (hdegree : p.natDegree = (N : ℕ)) (R : ℝ) (hR : 0 < R) :
    Real.log R - 1 / 2 ≤ (Real.pi * R ^ 2)⁻¹ *
      (∫ z in ball (0 : ℂ) R, polynomialLogPotential N p z) := by
  have hf : Measurable (polynomialLogPotential N p) := by
    change Measurable (fun z : ℂ => ((N : ℕ) : ℝ)⁻¹ * Real.log ‖p.eval z‖)
    exact measurable_const.mul (Real.measurable_log.comp p.continuous.norm.measurable)
  have hint : IntegrableOn (polynomialLogPotential N p) (ball 0 R) volume :=
    (integrableOn_polynomialLogPotential_compact N hp (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  have hradial := integrableOn_radial_circleAverage hf hint
  have hbase : IntegrableOn (fun r : ℝ => 2 * Real.pi * r * Real.log r) (Ioo 0 R) volume := by
    have hh : IntegrableOn (fun r : ℝ => 2 * Real.pi * (r * Real.log r)) (Icc 0 R) volume :=
      (Real.continuous_mul_log.const_mul (2 * Real.pi)).integrableOn_Icc
    simpa only [mul_assoc] using hh.mono_set Ioo_subset_Icc_self
  have hbound := setIntegral_mono_on hbase hradial measurableSet_Ioo
    (fun r hr => mul_le_mul_of_nonneg_left
      (circleAverage_polynomialLogPotential_ge N hp hdegree 0 r hr.1) (mul_nonneg (by positivity) hr.1.le))
  have hbaseval : (∫ r in Ioo 0 R, 2 * Real.pi * r * Real.log r) =
      Real.pi * R ^ 2 * (Real.log R - 1 / 2) := by
    calc
      _ = 2 * Real.pi * (∫ r in Ioo 0 R, r * Real.log r) := by
        simp only [mul_assoc, integral_const_mul]
      _ = _ := by rw [integral_radial_mul_log R hR]; ring
  rw [hbaseval, ← integral_ball_zero_eq_circleAverage hf hint] at hbound
  have hh := mul_le_mul_of_nonneg_left hbound
    (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg R)))
  have hn : Real.pi * R ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne')
  simpa only [← mul_assoc, inv_mul_cancel₀ hn, one_mul] using hh

end HeatFlow
