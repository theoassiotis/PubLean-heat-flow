module

public import HeatFlow.GUEMeanTraceMoments

@[expose] public section
noncomputable section

open MeasureTheory OV.MatrixModel

namespace HeatFlow

/-- Coupling canonical GUE on its own pinned probability space makes the
variance scaling of each normalized power trace literal. -/
theorem normalizedPowerTrace_finiteGUE_scale (N : Size) {s : ℝ} (hs : 0 ≤ s)
    (H : Hermitian (N : ℕ)) (k : ℕ) :
    normalizedPowerTrace N k (finiteGUE N s H) =
      (Real.sqrt s : ℂ) ^ k * normalizedPowerTrace N k (finiteGUE N 1 H) := by
  have he : finiteGUE N s H = (Real.sqrt s : ℂ) • finiteGUE N 1 H := by
    ext i j
    change (Real.sqrt (s / ((N : ℕ) : ℝ)) : ℂ) * H.val i j =
      (Real.sqrt s : ℂ) * ((Real.sqrt (1 / ((N : ℕ) : ℝ)) : ℂ) * H.val i j)
    rw [Real.sqrt_div hs, Real.sqrt_div zero_le_one, Real.sqrt_one]
    push_cast
    ring
  rw [he, normalizedPowerTrace, smul_pow, Matrix.trace_smul, smul_eq_mul, normalizedPowerTrace]
  ring

/-- Exact scale relation for every ordinary moment of the actual GUE mean
probability measure at zero deterministic source. -/
theorem integral_pow_meanCanonicalGUELaw_scale (N : Size) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂(meanDeformedGUELaw N s (Conditional.zeroHermitianSource N) : Measure ℝ)) =
      Real.sqrt s ^ k * ∫ x : ℝ,
        x ^ k ∂(meanDeformedGUELaw N 1 (Conditional.zeroHermitianSource N) : Measure ℝ) := by
  rw [integral_pow_meanCanonicalGUELaw_eq_normalizedPowerTrace N s hs k,
    integral_pow_meanCanonicalGUELaw_eq_normalizedPowerTrace N 1 zero_le_one k]
  simp_rw [normalizedPowerTrace_finiteGUE_scale N hs _ k, integral_const_mul,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]

end HeatFlow
