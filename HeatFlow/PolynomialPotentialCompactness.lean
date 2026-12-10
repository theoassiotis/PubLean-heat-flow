module

public import HeatFlow.DiskLogPotential

import Mathlib.Tactic.Linarith

/-! The monic disk mean excludes uniform collapse to minus infinity.
This does not assert subharmonic compactness or Hartogs' lemma. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Real Set Metric Filter
open scoped Topology ENNReal

namespace HeatFlow

/-- Every monic normalized logarithm exceeds any strict disk-mean lower threshold somewhere. -/
theorem exists_mem_ball_polynomialLogPotential_gt (N : Size) {p : Polynomial ℂ}
    (hp : p.Monic) (hdegree : p.natDegree = (N : ℕ)) (R : ℝ) (hR : 0 < R)
    (M : ℝ) (hM : M < Real.log R - 1 / 2) :
    ∃ z ∈ ball (0 : ℂ) R, M < polynomialLogPotential N p z := by
  by_contra h
  push Not at h
  have hint : IntegrableOn (polynomialLogPotential N p) (ball 0 R) volume :=
    (integrableOn_polynomialLogPotential_compact N hp (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  have hconst : IntegrableOn (fun _ : ℂ => M) (ball 0 R) volume :=
    (continuous_const.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  have hupper := setIntegral_mono_on hint hconst measurableSet_ball h
  rw [setIntegral_const, smul_eq_mul] at hupper
  have hvol : (volume : Measure ℂ).real (ball 0 R) = Real.pi * R ^ 2 := by
    simp [Measure.real, Complex.volume_ball, hR.le, ENNReal.toReal_mul, mul_comm]
  rw [hvol] at hupper
  have hlower := diskAverage_polynomialLogPotential_ge N hp hdegree R hR
  have hn : Real.pi * R ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne')
  have hmul := mul_le_mul_of_nonneg_left hupper (inv_nonneg.mpr
    (mul_nonneg Real.pi_pos.le (sq_nonneg R)))
  have hfinal : (Real.pi * R ^ 2)⁻¹ *
      (∫ z in ball (0 : ℂ) R, polynomialLogPotential N p z) ≤ M := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hn, one_mul] using hmul
  linarith

/-- No family of monic normalized logarithms can tend uniformly to minus infinity
on a fixed positive-radius closed disk along a nontrivial filter. -/
theorem not_uniform_collapse_polynomialLogPotential
    {ι : Type*} (l : Filter ι) [NeBot l] (N : ι → Size) (p : ι → Polynomial ℂ)
    (hp : ∀ i, (p i).Monic) (hdegree : ∀ i, (p i).natDegree = (N i : ℕ))
    (R : ℝ) (hR : 0 < R) :
    ¬ (∀ M : ℝ, ∀ᶠ i in l, ∀ z ∈ closedBall (0 : ℂ) R, polynomialLogPotential (N i) (p i) z ≤ M) := by
  intro hcollapse
  obtain ⟨i, hi⟩ := (hcollapse (Real.log R - 1)).exists
  obtain ⟨z, hz, hgt⟩ := exists_mem_ball_polynomialLogPotential_gt (N i) (hp i) (hdegree i)
    R hR (Real.log R - 1) (by linarith)
  exact (not_lt_of_ge (hi z (ball_subset_closedBall hz))) hgt

end HeatFlow
