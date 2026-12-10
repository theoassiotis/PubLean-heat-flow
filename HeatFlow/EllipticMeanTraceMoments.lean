module

public import HeatFlow.EllipticMeanSpectrumMeasure
public import HeatFlow.GUETraceRecursion
public import HeatFlow.SchurTriangularization
public import HeatFlow.HermitianZeroMoments

import Mathlib.Tactic.Ring

/-! Actual empirical complex monomial moments and expected elliptic power traces. -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Polynomial
open scoped BigOperators ENNReal

namespace HeatFlow

private theorem upper_triangular_mul_diag {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : Fin n) :
    (A*B) i i = A i i*B i i := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · simp

private theorem upper_triangular_pow_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsUpperTriangular) (k : ℕ) (i : Fin n) : (A^k) i i = (A i i)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, upper_triangular_mul_diag _ _ (hA.pow k) hA, ih, pow_succ]

/-- Every complex matrix power trace is the sum of powers of its characteristic roots,
with algebraic multiplicities and no diagonalizability assumption. -/
theorem trace_pow_eq_sum_charpoly_roots (N : Size) (A : Mat N) (k : ℕ) :
    Matrix.trace (A^k) = (A.charpoly.roots.map (fun z => z^k)).sum := by
  obtain ⟨s⟩ := exists_unitarySchurCertificate (N:ℕ) A
  have he : A = Unitary.conjStarAlgAut ℂ (Mat N) s.unitary s.triangular := by
    simpa only [Unitary.conjStarAlgAut_apply] using s.reconstruct
  rw [he, ← map_pow, trace_unitary_conjugate]
  rw [← he, s.roots_eq, Multiset.map_map]
  change (∑ i : Fin (N:ℕ), (s.triangular^k) i i) = ∑ i : Fin (N:ℕ), (s.triangular i i)^k
  exact Finset.sum_congr rfl (fun i _ => upper_triangular_pow_diag _ s.isUpperTriangular k i)

/-- Literal complex empirical eigenvalue monomials have the real normalized power trace as their integral. -/
theorem integral_eigenvalueMeasure_re_pow_eq_normalizedPowerTrace
    (N : Size) (A : Mat N) (k : ℕ) :
    (∫ z : ℂ, (z^k).re ∂eigenvalueMeasure N A) = (normalizedPowerTrace N k A).re := by
  obtain ⟨s⟩ := exists_unitarySchurCertificate (N:ℕ) A
  rw [integral_eigenvalueMeasure_of_root_tuple N A (fun i => s.triangular i i) s.roots_eq]
  rw [normalizedPowerTrace, show (N:ℂ) = ((N:ℝ):ℂ) by norm_cast, Complex.div_ofReal_re,
    trace_pow_eq_sum_charpoly_roots, s.roots_eq, Multiset.map_map]
  change (N:ℝ)⁻¹*(∑ i : Fin (N:ℕ), ((s.triangular i i)^k).re) =
    (∑ i : Fin (N:ℕ), (s.triangular i i)^k).re/(N:ℝ)
  rw [Complex.re_sum]
  exact inv_mul_eq_div _ _

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every normalized power trace under the actual elliptic Gaussian law is integrable. -/
theorem EllipticGaussian.integrable_normalizedPowerTrace
    {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N v c A) (k : ℕ) :
    Integrable (fun ω => normalizedPowerTrace N k (A ω)) P := by
  have := hA.isProbabilityMeasure
  exact ((hA.allFiniteLp_trace_pow k 1 (by norm_num)).integrable le_rfl).div_const _

/-- Actual one-particle elliptic monomial moments equal real parts of expected normalized traces.
The mean-law test integrability is explicit; no asymptotic spectral claim is used. -/
theorem EllipticGaussian.integral_re_pow_ellipticMeanSpectrumMeasure_eq_trace
    {P : Measure Ω} {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1) (k : ℕ)
    (hI : Integrable (fun z : ℂ => (z^k).re) (ellipticMeanSpectrumMeasure N c)) :
    (∫ z : ℂ, (z^k).re ∂ellipticMeanSpectrumMeasure N c) =
      (∫ ω, normalizedPowerTrace N k (A ω) ∂P).re := by
  have hh := hA.integrable_and_integral_eigenvalueMeasure hc (fun z : ℂ => (z^k).re)
    (by fun_prop) hI
  rw [hh.2]
  have hre : (∫ ω, normalizedPowerTrace N k (A ω) ∂P).re =
      ∫ ω, (normalizedPowerTrace N k (A ω)).re ∂P :=
    (Complex.reCLM.integral_comp_comm (hA.integrable_normalizedPowerTrace k)).symm
  rw [hre]
  apply integral_congr_ae
  exact ae_of_all _ (fun ω => integral_eigenvalueMeasure_re_pow_eq_normalizedPowerTrace N (A ω) k)

end HeatFlow
