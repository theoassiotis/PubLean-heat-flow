module

public import HeatFlow.PolynomialLogPotential
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Analytic.Polynomial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Circle integrability and the monic logarithmic mean lower bound used in Lemma 2.3. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Real
open scoped Topology

namespace HeatFlow

/-- Logarithmic polynomial values are genuinely integrable on every circle. -/
theorem circleIntegrable_log_norm_polynomial (p : Polynomial ℂ) (c : ℂ) (R : ℝ) :
    CircleIntegrable (fun z => Real.log ‖p.eval z‖) c R :=
  (analyticOnNhd_id.aeval_polynomial p).meromorphicOn.circleIntegrable_log_norm

/-- Jensen's monic circle lower bound, expressed through the actual polynomial values. -/
theorem circleAverage_log_norm_polynomial_ge {p : Polynomial ℂ} (hp : p.Monic)
    (c : ℂ) (R : ℝ) (hR : 0 < R) :
    (p.natDegree : ℝ) * Real.log R ≤ circleAverage (fun z => Real.log ‖p.eval z‖) c R := by
  let q : Polynomial ℂ := p.comp (C (R : ℂ) * X + C c)
  have hqdegree : (C (R : ℂ) * X + C c).natDegree = 1 := by
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (Complex.ofReal_ne_zero.mpr hR.ne')]
  have hqdeg : (C (R : ℂ) * X + C c).natDegree ≠ 0 := by rw [hqdegree]; exact one_ne_zero
  have hqlead : (C (R : ℂ) * X + C c).leadingCoeff = (R : ℂ) := by
    rw [← Polynomial.coeff_natDegree, hqdegree]
    simp
  have hlead : q.leadingCoeff = (R : ℂ) ^ p.natDegree := by
    dsimp only [q]
    rw [Polynomial.leadingCoeff_comp hqdeg, hp.leadingCoeff, one_mul, hqlead]
  have hloglead : Real.log ‖q.leadingCoeff‖ = (p.natDegree : ℝ) * Real.log R := by
    rw [hlead, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, Real.log_pow]
  have hsum : 0 ≤ (q.roots.map (fun a => Real.posLog ‖a‖)).sum := by
    apply Multiset.sum_nonneg
    intro a ha
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp ha
    exact Real.posLog_nonneg
  have hbound : Real.log ‖q.leadingCoeff‖ ≤ q.logMahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots]
    linarith
  rw [hloglead] at hbound
  convert hbound using 1
  rw [Polynomial.logMahlerMeasure_def, circleAverage_eq_circleAverage_zero_one]
  congr 1
  funext z
  simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

theorem circleIntegrable_polynomialLogPotential (N : Size) (p : Polynomial ℂ) (c : ℂ) (R : ℝ) :
    CircleIntegrable (polynomialLogPotential N p) c R :=
  (circleIntegrable_log_norm_polynomial p c R).const_mul _

/-- The exact degree-N normalized monic circle mean is at least log R. -/
theorem circleAverage_polynomialLogPotential_ge (N : Size) {p : Polynomial ℂ}
    (hp : p.Monic) (hdegree : p.natDegree = (N : ℕ)) (c : ℂ) (R : ℝ) (hR : 0 < R) :
    Real.log R ≤ circleAverage (polynomialLogPotential N p) c R := by
  have hb := circleAverage_log_norm_polynomial_ge hp c R hR
  rw [hdegree] at hb
  have hn : (((N : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast N.pos.ne'
  have hh := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Nat.cast_nonneg (N : ℕ)))
  change Real.log R ≤ circleAverage (fun z => ((N : ℕ) : ℝ)⁻¹ • Real.log ‖p.eval z‖) c R
  rw [circleAverage_fun_smul]
  simpa only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul] using hh

end HeatFlow
