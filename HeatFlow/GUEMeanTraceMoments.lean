module

public import HeatFlow.MeanHermitianEigenvalues
public import HeatFlow.GUETraceRecursion
public import HeatFlow.ConditionalGinibreInputs

import Mathlib.Tactic.Ring

/-! Actual mean GUE eigenvalue moments and normalized power traces, with intrinsic integrability. -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open OV.MatrixModel
open scoped ENNReal BigOperators

namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The deterministic power-trace identity uses the same ordered spectrum as the actual mean law. -/
theorem trace_pow_eq_sum_ordered (N : Size) (B : Hermitian (N:ℕ)) (k : ℕ) :
    Matrix.trace (B.val^k) = ∑ i : Fin (N:ℕ), (((eigenvalues B).x i : ℂ)^k) := by
  calc
    _ = ∑ i : Fin (N:ℕ), ((B.property.eigenvalues i : ℂ)^k) := by
      conv_lhs => rw [B.property.spectral_theorem, ← map_pow]
      rw [trace_unitary_conjugate, Matrix.diagonal_pow, Matrix.trace_diagonal]
      rfl
    _ = _ := sum_eigenvalues B (fun x : ℝ => (x:ℂ)^k)

/-- Real power traces are precisely the ordered real eigenvalue power sums. -/
theorem trace_pow_re_eq_sum_ordered (N : Size) (B : Hermitian (N:ℕ)) (k : ℕ) :
    (Matrix.trace (B.val^k)).re = ∑ i : Fin (N:ℕ), (eigenvalues B).x i^k := by
  rw [trace_pow_eq_sum_ordered, Complex.re_sum]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]

/-- All polynomial tests of each ordered eigenvalue are integrable when all entry moments are. -/
theorem integrable_ordered_eigenvalue_pow_of_entry_moments
    (P : Measure Ω) [IsFiniteMeasure P] (N : Size) (B : Ω → Hermitian (N:ℕ))
    (hB : Measurable B)
    (hentry : ∀ p : ℝ≥0∞, p ≠ ∞ → ∀ i j, MemLp (fun ω => (B ω).val i j) p P)
    (k : ℕ) (i : Fin (N:ℕ)) :
    Integrable (fun ω => (eigenvalues (B ω)).x i^k) P := by
  by_cases hk : k = 0
  · subst k
    simpa only [pow_zero] using (integrable_const (1:ℝ) : Integrable (fun _ : Ω => (1:ℝ)) P)
  have hm : MemLp (fun ω => entryNormSum (B ω)) (k:ℝ≥0∞) P := by
    change MemLp (fun ω => ∑ a : Fin (N:ℕ), ∑ b : Fin (N:ℕ), ‖(B ω).val a b‖) _ P
    exact memLp_finsetSum _ (fun a _ => memLp_finsetSum _ (fun b _ =>
      (hentry k (by simp) a b).norm))
  apply (hm.integrable_norm_pow hk).mono'
    ((measurable_ordered_eigenvalue B hB i).pow_const k).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (ordered_eigenvalue_norm_le (B ω) i).trans (le_abs_self _)

/-- The actual real mean law has every ordinary moment, with no extra moment hypotheses. -/
theorem integrable_pow_meanHermitianEigenvalueMeasure_of_entry_moments
    (P : Measure Ω) [IsFiniteMeasure P] (N : Size) (B : Ω → Hermitian (N:ℕ))
    (hB : Measurable B)
    (hentry : ∀ p : ℝ≥0∞, p ≠ ∞ → ∀ i j, MemLp (fun ω => (B ω).val i j) p P)
    (k : ℕ) : Integrable (fun x : ℝ => x^k) (meanHermitianEigenvalueMeasure P N B) :=
  integrable_meanHermitianEigenvalueMeasure P N B hB _ (by fun_prop)
    (integrable_ordered_eigenvalue_pow_of_entry_moments P N B hB hentry k)

/-- Mean-law ordinary moments equal expectations of normalized real power traces. -/
theorem integral_pow_meanHermitianEigenvalueMeasure_eq_trace
    (P : Measure Ω) [IsFiniteMeasure P] (N : Size) (B : Ω → Hermitian (N:ℕ))
    (hB : Measurable B)
    (hentry : ∀ p : ℝ≥0∞, p ≠ ∞ → ∀ i j, MemLp (fun ω => (B ω).val i j) p P)
    (k : ℕ) :
    (∫ x : ℝ, x^k ∂meanHermitianEigenvalueMeasure P N B) =
      ∫ ω, (Matrix.trace ((B ω).val^k)).re/(N:ℝ) ∂P := by
  rw [integral_meanHermitianEigenvalueMeasure P N B hB (fun x : ℝ => x^k) (by fun_prop)
    (integrable_ordered_eigenvalue_pow_of_entry_moments P N B hB hentry k)]
  apply integral_congr_ae
  exact ae_of_all _ (fun ω => by
    change (N:ℝ)⁻¹ * (∑ i : Fin (N:ℕ), (eigenvalues (B ω)).x i^k) = _
    rw [← trace_pow_re_eq_sum_ordered]
    exact inv_mul_eq_div _ _)

/-- All ordinary moments of the actual zero-source canonical GUE mean law are integrable. -/
theorem integrable_pow_meanCanonicalGUELaw (N : Size) (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    Integrable (fun x : ℝ => x^k)
      (meanDeformedGUELaw N s (Conditional.zeroHermitianSource N) : Measure ℝ) := by
  apply integrable_pow_meanHermitianEigenvalueMeasure_of_entry_moments _ N _
    (measurable_deformedGUEHermitian N s (Conditional.zeroHermitianSource N))
  intro p hp i j
  simpa only [deformedGUEHermitian, Conditional.zeroHermitianSource, zero_add] using
    (finiteGUE_elliptic N s hs).memLp_entry p hp i j

/-- The normalized complex GUE power trace is a genuine Bochner-integrable random variable. -/
theorem integrable_normalizedPowerTrace_finiteGUE (N : Size) (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    Integrable (fun H => normalizedPowerTrace N k (finiteGUE N s H))
      (gaussianHermitianLaw (N:ℕ)) :=
  (((finiteGUE_elliptic N s hs).allFiniteLp_trace_pow k 1 (by norm_num)).integrable le_rfl).div_const _

/-- The actual canonical GUE mean moment is the real part of the expected normalized power trace. -/
theorem integral_pow_meanCanonicalGUELaw_eq_normalizedPowerTrace
    (N : Size) (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    (∫ x : ℝ, x^k ∂(meanDeformedGUELaw N s (Conditional.zeroHermitianSource N) : Measure ℝ)) =
      (∫ H, normalizedPowerTrace N k (finiteGUE N s H) ∂gaussianHermitianLaw (N:ℕ)).re := by
  have hentry : ∀ p : ℝ≥0∞, p ≠ ∞ → ∀ i j,
      MemLp (fun H => (deformedGUEHermitian N s (Conditional.zeroHermitianSource N) H).val i j)
        p (gaussianHermitianLaw (N:ℕ)) := by
    intro p hp i j
    simpa only [deformedGUEHermitian, Conditional.zeroHermitianSource, zero_add] using
      (finiteGUE_elliptic N s hs).memLp_entry p hp i j
  have hh := integral_pow_meanHermitianEigenvalueMeasure_eq_trace (gaussianHermitianLaw (N:ℕ)) N
    (deformedGUEHermitian N s (Conditional.zeroHermitianSource N))
    (measurable_deformedGUEHermitian N s (Conditional.zeroHermitianSource N)) hentry k
  change (∫ x : ℝ, x^k ∂meanHermitianEigenvalueMeasure (gaussianHermitianLaw (N:ℕ)) N
    (deformedGUEHermitian N s (Conditional.zeroHermitianSource N))) = _
  rw [hh]
  have hre : (∫ H, normalizedPowerTrace N k (finiteGUE N s H) ∂gaussianHermitianLaw (N:ℕ)).re =
      ∫ H, (normalizedPowerTrace N k (finiteGUE N s H)).re ∂gaussianHermitianLaw (N:ℕ) :=
    (Complex.reCLM.integral_comp_comm (integrable_normalizedPowerTrace_finiteGUE N s hs k)).symm
  rw [hre]
  apply integral_congr_ae
  exact ae_of_all _ (fun H => by
    simp only [deformedGUEHermitian, Conditional.zeroHermitianSource, zero_add, normalizedPowerTrace]
    rw [show (N:ℂ) = ((N:ℝ):ℂ) by norm_cast, Complex.div_ofReal_re])

end HeatFlow
