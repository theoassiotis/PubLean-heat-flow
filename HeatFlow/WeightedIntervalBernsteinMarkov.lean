module

public import HeatFlow.ArcsineChebyshev
public import HeatFlow.WeightedPolynomialNorm
import Mathlib.Topology.ContinuousMap.Weierstrass

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Polynomial Set

namespace HeatFlow

private theorem exists_polynomial_between_weight_and_exp_mul (a b : ℝ) (hab : a ≤ b)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc a b)) (hwpos : ∀ x ∈ Icc a b, 0 < w x)
    (η : ℝ) (hη : 0 < η) :
    ∃ W : Polynomial ℝ, ∀ x ∈ Icc a b, w x ≤ W.eval x ∧ W.eval x ≤ Real.exp η * w x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hw
  have hm : 0 < w x₀ := hwpos x₀ hx₀
  have he : 1 < Real.exp η := by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hη
  let δ := (Real.exp η - 1) * w x₀ / 2
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr he) hm) (by norm_num)
  obtain ⟨W, hW⟩ := exists_polynomial_near_of_continuousOn a b
    (fun x => (1 + Real.exp η) / 2 * w x) (continuousOn_const.mul hw) δ hδ
  refine ⟨W, fun x hx => ?_⟩
  have hdist := abs_lt.mp (hW x hx)
  have hwm : w x₀ ≤ w x := hmin hx
  have hs := mul_le_mul_of_nonneg_left hwm (sub_nonneg.mpr he.le)
  dsimp only [δ] at hdist
  constructor <;> nlinarith [hdist.1, hdist.2, hs]

/-- The exact weighted integral is finite for every polynomial and every continuous potential. -/
theorem integrable_weightedPolynomialNormSq_complexArcsine (R : ℝ) (hR : 0 < R)
    (U : ℂ → ℝ) (hU : Continuous U) (N : ℕ) (p : Polynomial ℂ) :
    Integrable (fun z => ‖p.eval z‖ ^ 2 * Real.exp (-2 * (N : ℝ) * U z))
      (complexArcsineMeasure R) := by
  let _ := complexArcsineMeasure_probability R hR
  have hmem : ∀ᵐ z ∂complexArcsineMeasure R, z ∈ arcsineInterval R :=
    mem_ae_iff.mpr (complexArcsineMeasure_compl_interval R)
  have hcont : Continuous (fun z => ‖p.eval z‖ ^ 2 * Real.exp (-2 * (N : ℝ) * U z)) :=
    (p.continuous.norm.pow 2).mul (Real.continuous_exp.comp (hU.const_mul _))
  have hi := hcont.continuousOn.integrableOn_compact (μ := complexArcsineMeasure R)
    (isCompact_arcsineInterval R)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at hi

/-- A finite weighted point-evaluation bound on the interval, with a polynomial
degree factor and any prescribed positive exponential rate. -/
theorem norm_polynomial_eval_weighted_le_arcsine_finite (R : ℝ) (hR : 0 < R)
    (U : ℂ → ℝ) (hU : Continuous U) (η : ℝ) (hη : 0 < η) :
    ∃ d : ℕ, ∀ (N : ℕ) (p : Polynomial ℂ), p.natDegree ≤ N →
      ∀ z ∈ arcsineInterval R,
        ‖p.eval z‖ * Real.exp (-(N : ℝ) * U z) ≤
          Real.sqrt (2 * (N : ℝ) * (d : ℝ) + 1) * Real.exp (η * (N : ℝ)) *
            Real.sqrt (weightedPolynomialNormSq (complexArcsineMeasure R) U N p) := by
  let w (x : ℝ) := Real.exp (-U (x : ℂ))
  obtain ⟨W, hW⟩ := exists_polynomial_between_weight_and_exp_mul (-R) R (by linarith)
    w ((Real.continuous_exp.comp (hU.comp Complex.continuous_ofReal).neg).continuousOn)
    (fun _ _ => Real.exp_pos _) η hη
  let d := W.natDegree + 1
  refine ⟨d, fun N p hp z hz => ?_⟩
  let q := p * (W.map Complex.ofRealHom) ^ N
  have hdeg : q.natDegree ≤ N * d := by
    dsimp only [q, d]
    calc
      _ ≤ p.natDegree + ((W.map Complex.ofRealHom) ^ N).natDegree := Polynomial.natDegree_mul_le
      _ ≤ N + N * W.natDegree :=
        Nat.add_le_add hp (Polynomial.natDegree_pow_le_of_le N Polynomial.natDegree_map_le)
      _ = N * (W.natDegree + 1) := by simp [Nat.mul_add, Nat.add_comm]
  have hpoint (x : ℝ) (hx : x ∈ Icc (-R) R) :
      ‖p.eval (x : ℂ)‖ * Real.exp (-(N : ℝ) * U (x : ℂ)) ≤ ‖q.eval (x : ℂ)‖ ∧
        ‖q.eval (x : ℂ)‖ ≤
          ‖p.eval (x : ℂ)‖ * (Real.exp (η * (N : ℝ)) * Real.exp (-(N : ℝ) * U (x : ℂ))) := by
    have hwx : 0 ≤ w x := (Real.exp_pos _).le
    have hWx := hW x hx
    have hpos : 0 ≤ W.eval x := hwx.trans hWx.1
    have heval : (W.map Complex.ofRealHom).eval (x : ℂ) = (↑(W.eval x) : ℂ) :=
      Polynomial.eval_map_apply Complex.ofRealHom x
    have hv : (w x) ^ N = Real.exp (-(N : ℝ) * U (x : ℂ)) := by
      dsimp only [w]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hg : (Real.exp η * w x) ^ N =
        Real.exp (η * (N : ℝ)) * Real.exp (-(N : ℝ) * U (x : ℂ)) := by
      rw [mul_pow, hv, ← Real.exp_nat_mul, mul_comm (N : ℝ) η]
    simp only [q, Polynomial.eval_mul, Polynomial.eval_pow, heval, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    exact ⟨mul_le_mul_of_nonneg_left (hv ▸ pow_le_pow_left₀ hwx hWx.1 N) (norm_nonneg _),
      mul_le_mul_of_nonneg_left (hg ▸ pow_le_pow_left₀ hpos hWx.2 N) (norm_nonneg _)⟩
  have hleft (z : ℂ) (hz : z ∈ arcsineInterval R) :
      ‖p.eval z‖ * Real.exp (-(N : ℝ) * U z) ≤ ‖q.eval z‖ := by
    obtain ⟨x, hx, rfl⟩ := hz
    exact (hpoint x hx).1
  have hsup := norm_polynomial_eval_le_complexArcsine R hR q (N * d) hdeg hz
  have hmass : ∀ᵐ x ∂complexArcsineMeasure R, x ∈ arcsineInterval R :=
    mem_ae_iff.mpr (complexArcsineMeasure_compl_interval R)
  have hint :
      (∫ y, ‖q.eval y‖ ^ 2 ∂complexArcsineMeasure R) ≤
        Real.exp (η * (N : ℝ)) ^ 2 * weightedPolynomialNormSq (complexArcsineMeasure R) U N p := by
    rw [weightedPolynomialNormSq, ← integral_const_mul]
    apply integral_mono_ae (integrable_polynomial_norm_sq_complexArcsine R hR q)
      ((integrable_weightedPolynomialNormSq_complexArcsine R hR U hU N p).const_mul _)
    filter_upwards [hmass] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    calc
      _ ≤ (‖p.eval (x : ℂ)‖ *
          (Real.exp (η * (N : ℝ)) * Real.exp (-(N : ℝ) * U (x : ℂ)))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hpoint x hx).2 2
      _ = _ := by
        have hpow : Real.exp (-(N : ℝ) * U (x : ℂ)) ^ 2 =
            Real.exp (-2 * (N : ℝ) * U (x : ℂ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          norm_num
          ring
        rw [mul_pow, mul_pow, hpow]
        ring
  have hL2 := Real.sqrt_le_sqrt hint
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)] at hL2
  calc
    _ ≤ ‖q.eval z‖ := hleft z hz
    _ ≤ Real.sqrt (2 * ((N * d : ℕ) : ℝ) + 1) *
        Real.sqrt (∫ y : ℂ, ‖q.eval y‖ ^ 2 ∂complexArcsineMeasure R) := hsup
    _ ≤ _ := by
      push_cast
      rw [mul_assoc 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hL2 (Real.sqrt_nonneg _)

/-- The supremum of the actual weighted polynomial modulus over the embedded interval. -/
def weightedArcsinePolynomialSup (R : ℝ) (U : ℂ → ℝ) (N : ℕ)
    (p : Polynomial ℂ) : ℝ :=
  sSup ((fun z => ‖p.eval z‖ * Real.exp (-(N : ℝ) * U z)) '' arcsineInterval R)

private theorem weightedArcsinePolynomialSup_le_of_forall (R : ℝ) (hR : 0 < R)
    (U : ℂ → ℝ) (N : ℕ) (p : Polynomial ℂ) {b : ℝ}
    (hb : ∀ z ∈ arcsineInterval R, ‖p.eval z‖ * Real.exp (-(N : ℝ) * U z) ≤ b) :
    weightedArcsinePolynomialSup R U N p ≤ b := by
  have hn : (arcsineInterval R).Nonempty := by
    refine ⟨(0 : ℂ), (0 : ℝ), ?_, Complex.ofReal_zero⟩
    exact ⟨neg_nonpos.mpr hR.le, hR.le⟩
  apply csSup_le (hn.image _)
  rintro _ ⟨z, hz, rfl⟩
  exact hb z hz

/-- Finite weighted Bernstein–Markov estimate for the literal interval supremum. -/
theorem weightedArcsinePolynomialSup_le_arcsine_finite (R : ℝ) (hR : 0 < R)
    (U : ℂ → ℝ) (hU : Continuous U) (η : ℝ) (hη : 0 < η) :
    ∃ d : ℕ, ∀ (N : ℕ) (p : Polynomial ℂ), p.natDegree ≤ N →
      weightedArcsinePolynomialSup R U N p ≤
        Real.sqrt (2 * (N : ℝ) * (d : ℝ) + 1) * Real.exp (η * (N : ℝ)) *
          Real.sqrt (weightedPolynomialNormSq (complexArcsineMeasure R) U N p) := by
  obtain ⟨d, hd⟩ := norm_polynomial_eval_weighted_le_arcsine_finite R hR U hU η hη
  exact ⟨d, fun N p hp => weightedArcsinePolynomialSup_le_of_forall R hR U N p (hd N p hp)⟩

private theorem sqrt_bernsteinMarkov_degree_factor_le_exp (d N : ℕ) (η : ℝ) (hη : 0 < η) :
    Real.sqrt (2 * (N : ℝ) * (d : ℝ) + 1) ≤
      Real.sqrt (1 + (d : ℝ) / η) * Real.exp (η * (N : ℝ)) := by
  let D : ℝ := 1 + (d : ℝ) / η
  have hD : 1 ≤ D := by
    dsimp only [D]
    linarith [div_nonneg (show 0 ≤ (d : ℝ) by positivity) hη.le]
  have hDη : (d : ℝ) ≤ D * η := by
    dsimp only [D]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hη.ne']
    linarith
  have hpoly : 2 * (N : ℝ) * (d : ℝ) + 1 ≤ D * Real.exp (2 * η * (N : ℝ)) := by
    calc
      _ ≤ 2 * (N : ℝ) * (D * η) + D :=
        add_le_add (mul_le_mul_of_nonneg_left hDη (by positivity)) hD
      _ = D * (2 * η * (N : ℝ) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (zero_le_one.trans hD)
  have h := Real.sqrt_le_sqrt hpoly
  rw [Real.sqrt_mul (zero_le_one.trans hD)] at h
  have he : Real.exp (2 * η * (N : ℝ)) = (Real.exp (η * (N : ℝ))) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, Real.sqrt_sq (Real.exp_nonneg _)] at h
  exact h

/-- Weighted Bernstein–Markov property of the actual arcsine measure on the
embedded interval for the continuous positive weight `exp (-U)`. This is a
norm comparison for complex polynomials, with no restriction on their roots. -/
theorem weightedArcsinePolynomialSup_le_arcsine (R : ℝ) (hR : 0 < R)
    (U : ℂ → ℝ) (hU : Continuous U) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (p : Polynomial ℂ), p.natDegree ≤ N →
      weightedArcsinePolynomialSup R U N p ≤ C * (1 + ε) ^ N *
        Real.sqrt (weightedPolynomialNormSq (complexArcsineMeasure R) U N p) := by
  have hε' : 1 < 1 + ε := by linarith
  let η := Real.log (1 + ε) / 2
  have hη : 0 < η := half_pos (Real.log_pos hε')
  obtain ⟨d, hd⟩ := weightedArcsinePolynomialSup_le_arcsine_finite R hR U hU η hη
  let C := Real.sqrt (1 + (d : ℝ) / η)
  have hC : 0 < C := by
    apply Real.sqrt_pos.mpr
    positivity
  refine ⟨C, hC, fun N p hp => ?_⟩
  have he : Real.exp (η * (N : ℝ)) * Real.exp (η * (N : ℝ)) = (1 + ε) ^ N := by
    rw [← Real.exp_add, show η * (N : ℝ) + η * (N : ℝ) =
      (N : ℝ) * Real.log (1 + ε) by dsimp only [η]; ring, Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans hε')]
  calc
    _ ≤ Real.sqrt (2 * (N : ℝ) * (d : ℝ) + 1) * Real.exp (η * (N : ℝ)) *
          Real.sqrt (weightedPolynomialNormSq (complexArcsineMeasure R) U N p) := hd N p hp
    _ ≤ (C * Real.exp (η * (N : ℝ))) * Real.exp (η * (N : ℝ)) *
          Real.sqrt (weightedPolynomialNormSq (complexArcsineMeasure R) U N p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (sqrt_bernsteinMarkov_degree_factor_le_exp d N η hη) (Real.exp_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc C, he]

end HeatFlow
