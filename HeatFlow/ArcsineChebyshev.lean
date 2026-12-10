module

public import HeatFlow.Arcsine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
Normalized Chebyshev orthogonality for the explicit arcsine density. These are
unweighted interval estimates toward the elementary input in Lemma 6.1 of
arXiv:2608.05185v2; no weighted extremality criterion is proved here.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Polynomial
open scoped ENNReal Topology

namespace HeatFlow

/-- Integral identification with Mathlib's unnormalized Chebyshev measure.
This uses the public integration API, without unfolding its private definition. -/
theorem integral_arcsine_one_eq_smul_integral_measureT (f : ℝ → ℝ) :
    (∫ x, f x ∂arcsineMeasure 1) = (1 / Real.pi) * ∫ x, f x ∂Polynomial.Chebyshev.measureT := by
  rw [arcsineMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_arcsineDensity 1) (ae_of_all _ fun x => by split_ifs <;> simp) f]
  have hden (x : ℝ) :
      (if x ∈ Ioo (-1) 1 then ENNReal.ofReal (arcsineKernel 1 x) else 0).toReal • f x =
        (Ioo (-1) 1).indicator (fun x => arcsineKernel 1 x * f x) x := by
    by_cases hx : x ∈ Ioo (-1) 1 <;>
      simp [hx, ENNReal.toReal_ofReal (arcsineKernel_nonneg 1 x), smul_eq_mul]
  simp_rw [hden]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hkernel (x : ℝ) : arcsineKernel 1 x * f x =
      (1 / Real.pi) * (f x * (Real.sqrt (1 - x ^ 2))⁻¹) := by
    simp only [arcsineKernel, one_pow, one_div, mul_inv_rev]
    ring
  simp_rw [hkernel]
  rw [intervalIntegral.integral_const_mul, Polynomial.Chebyshev.integral_measureT]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  change f x * (Real.sqrt (1 - x ^ 2))⁻¹ = f x * Real.sqrt ((1 - x ^ 2)⁻¹)
  rw [Real.sqrt_inv]

/-- Exact identification of the literal probability density with Mathlib's
unnormalized Chebyshev integration measure, including the null endpoint. -/
theorem arcsineMeasure_one_eq_smul_measureT :
    arcsineMeasure 1 = ENNReal.ofReal (1 / Real.pi) • Polynomial.Chebyshev.measureT := by
  have : IsProbabilityMeasure (arcsineMeasure 1) := arcsineMeasure_probability 1 zero_lt_one
  have : IsFiniteMeasure Polynomial.Chebyshev.measureT :=
    (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).mp
      (Polynomial.Chebyshev.integrable_measureT continuousOn_const)
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ s))).mp
  simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / Real.pi)]
  have hi := integral_arcsine_one_eq_smul_integral_measureT (s.indicator (fun _ => (1 : ℝ)))
  simpa only [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one, measureReal_def] using hi

/-- The exact normalized cosine integration formula for the explicit density. -/
theorem integral_arcsine_one_eq_integral_cos (f : ℝ → ℝ) :
    (∫ x, f x ∂arcsineMeasure 1) = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) := by
  rw [arcsineMeasure_one_eq_smul_measureT, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    Polynomial.Chebyshev.integral_measureT_eq_integral_cos]

theorem integrable_arcsine_one_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) : Integrable f (arcsineMeasure 1) := by
  rw [arcsineMeasure_one_eq_smul_measureT]
  exact (Polynomial.Chebyshev.integrable_measureT hf).smul_measure ENNReal.ofReal_ne_top

/-- Off-diagonal Chebyshev orthogonality under the actual arcsine probability. -/
theorem integral_chebyshev_mul_arcsine_one_of_ne {n m : ℕ} (hnm : n ≠ m) :
    (∫ x, (Polynomial.Chebyshev.T ℝ n).eval x *
      (Polynomial.Chebyshev.T ℝ m).eval x ∂arcsineMeasure 1) = 0 := by
  rw [arcsineMeasure_one_eq_smul_measureT, integral_smul_measure,
    Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hnm]
  simp

/-- The constant Chebyshev polynomial has squared norm one. -/
theorem integral_chebyshev_zero_sq_arcsine_one :
    (∫ x, (Polynomial.Chebyshev.T ℝ 0).eval x *
      (Polynomial.Chebyshev.T ℝ 0).eval x ∂arcsineMeasure 1) = 1 := by
  rw [arcsineMeasure_one_eq_smul_measureT, integral_smul_measure,
    Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  exact one_div_mul_cancel Real.pi_ne_zero

/-- Every positive-degree Chebyshev polynomial has squared norm one half. -/
theorem integral_chebyshev_sq_arcsine_one {n : ℕ} (hn : n ≠ 0) :
    (∫ x, (Polynomial.Chebyshev.T ℝ n).eval x *
      (Polynomial.Chebyshev.T ℝ n).eval x ∂arcsineMeasure 1) = 1 / 2 := by
  rw [arcsineMeasure_one_eq_smul_measureT, integral_smul_measure,
    Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hn,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]


/-- Integrating against the explicit arcsine density is an ordinary weighted
interval integral, with its null endpoints removed. -/
theorem integral_arcsine_eq_interval (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ) :
    (∫ x, f x ∂arcsineMeasure R) = ∫ x in (-R)..R, arcsineKernel R x * f x := by
  rw [arcsineMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_arcsineDensity R) (ae_of_all _ fun x => by split_ifs <;> simp) f]
  have hden (x : ℝ) :
      (if x ∈ Ioo (-R) R then ENNReal.ofReal (arcsineKernel R x) else 0).toReal • f x =
        (Ioo (-R) R).indicator (fun x => arcsineKernel R x * f x) x := by
    by_cases hx : x ∈ Ioo (-R) R <;>
      simp [hx, ENNReal.toReal_ofReal (arcsineKernel_nonneg R x), smul_eq_mul]
  simp_rw [hden]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (show -R ≤ R by linarith)]

theorem arcsineKernel_scale (R : ℝ) (hR : 0 < R) (x : ℝ) :
    R * arcsineKernel R (R * x) = arcsineKernel 1 x := by
  have hsqrt : Real.sqrt (R ^ 2 - (R * x) ^ 2) = R * Real.sqrt (1 - x ^ 2) := by
    rw [show R ^ 2 - (R * x) ^ 2 = R ^ 2 * (1 - x ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  simp [arcsineKernel, hsqrt, mul_inv_rev, mul_left_comm, mul_comm, hR.ne']

/-- Exact scaling of the actual density from `[-1,1]` to `[-R,R]`. -/
theorem integral_arcsine_scale (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ) :
    (∫ x, f x ∂arcsineMeasure R) = ∫ x, f (R * x) ∂arcsineMeasure 1 := by
  rw [integral_arcsine_eq_interval R hR,
    integral_arcsine_eq_interval 1 zero_lt_one]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (fun x => arcsineKernel R x * f x) R (a := -1) (b := 1)
  simp only [smul_eq_mul, mul_neg_one, mul_one] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  change R * (arcsineKernel R (R * x) * f (R * x)) = arcsineKernel 1 x * f (R * x)
  rw [← mul_assoc, arcsineKernel_scale R hR x]

/-- Normalized Chebyshev orthogonality on every positive-radius interval. -/
theorem integral_chebyshev_mul_arcsine (R : ℝ) (hR : 0 < R) (n m : ℕ) :
    (∫ x, (Polynomial.Chebyshev.T ℝ n).eval (x / R) *
      (Polynomial.Chebyshev.T ℝ m).eval (x / R) ∂arcsineMeasure R) =
      if n = m then (if n = 0 then 1 else 1 / 2) else 0 := by
  rw [integral_arcsine_scale R hR]
  simp only [mul_div_cancel_left₀ _ hR.ne']
  by_cases hnm : n = m
  · subst m
    rw [ite_eq_left rfl]
    by_cases hn : n = 0
    · subst n
      rw [ite_eq_left rfl]
      exact integral_chebyshev_zero_sq_arcsine_one
    · rw [ite_eq_right hn]
      exact integral_chebyshev_sq_arcsine_one hn
  · rw [ite_eq_right hnm]
    exact integral_chebyshev_mul_arcsine_one_of_ne hnm

/-- Chebyshev evaluations have absolute value at most one on the source interval. -/
theorem abs_chebyshev_eval_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    |(Polynomial.Chebyshev.T ℝ n).eval x| ≤ 1 := by
  have heq := Polynomial.Chebyshev.T_real_cos (Real.arccos x) (n : ℤ)
  rw [Real.cos_arccos hx.1 hx.2] at heq
  rw [heq]
  exact Real.abs_cos_le_one _


theorem integrable_arcsine_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (R : ℝ) (hR : 0 < R) {f : ℝ → E}
    (hf : ContinuousOn f (Icc (-R) R)) : Integrable f (arcsineMeasure R) := by
  have := arcsineMeasure_probability R hR
  have hmem : ∀ᵐ x ∂arcsineMeasure R, x ∈ Icc (-R) R := by
    have hh : ∀ᵐ x ∂arcsineMeasure R, x ∈ (arcsineMeasure R).support :=
      (arcsineMeasure R).support_mem_ae
    simpa only [support_arcsineMeasure R hR] using hh
  have hint := hf.integrableOn_compact (μ := arcsineMeasure R) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at hint

def arcsineChebyshev (R : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ n).eval (x / R)

def arcsineChebyshevWeight (n : ℕ) : ℝ := if n = 0 then 1 else 1 / 2

theorem continuous_arcsineChebyshev (R : ℝ) (n : ℕ) : Continuous (arcsineChebyshev R n) := by
  unfold arcsineChebyshev
  fun_prop

theorem integral_arcsineChebyshev_mul (R : ℝ) (hR : 0 < R) (n m : ℕ) :
    (∫ x, arcsineChebyshev R n x * arcsineChebyshev R m x ∂arcsineMeasure R) =
      if n = m then arcsineChebyshevWeight n else 0 :=
  integral_chebyshev_mul_arcsine R hR n m

/-- A finite Chebyshev expansion with arbitrary complex coefficients. -/
def arcsineChebyshevExpansion {d : ℕ} (R : ℝ) (a : Fin (d + 1) → ℂ) (x : ℝ) : ℂ :=
  ∑ i, a i * (arcsineChebyshev R i.val x : ℂ)

private theorem complex_mul_star_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Complex.star_def, Complex.mul_conj']
  push_cast
  ring

/-- Parseval for finite complex Chebyshev expansions under the actual arcsine law. -/
theorem integral_norm_sq_arcsineChebyshevExpansion {d : ℕ} (R : ℝ) (hR : 0 < R)
    (a : Fin (d + 1) → ℂ) :
    (∫ x, ‖arcsineChebyshevExpansion R a x‖ ^ 2 ∂arcsineMeasure R) =
      ∑ i, ‖a i‖ ^ 2 * arcsineChebyshevWeight i.val := by
  have heq (x : ℝ) : arcsineChebyshevExpansion R a x * star (arcsineChebyshevExpansion R a x) =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (a i * star (a j)) * ((arcsineChebyshev R i.val x * arcsineChebyshev R j.val x : ℝ) : ℂ) := by
    simp only [arcsineChebyshevExpansion, star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hterm (i j : Fin (d + 1)) : Integrable (fun x => (a i * star (a j)) *
      ((arcsineChebyshev R i.val x * arcsineChebyshev R j.val x : ℝ) : ℂ)) (arcsineMeasure R) :=
    (integrable_arcsine_of_continuousOn R hR
      (Complex.continuous_ofReal.comp ((continuous_arcsineChebyshev R i.val).mul
        (continuous_arcsineChebyshev R j.val))).continuousOn).const_mul _
  have hc : (∫ x, arcsineChebyshevExpansion R a x * star (arcsineChebyshevExpansion R a x)
      ∂arcsineMeasure R) = ∑ i : Fin (d + 1),
        a i * star (a i) * (arcsineChebyshevWeight i.val : ℂ) := by
    simp_rw [heq]
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hterm i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum Finset.univ (fun j _ => hterm i j)]
    simp_rw [integral_const_mul, integral_complex_ofReal, integral_arcsineChebyshev_mul R hR]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i.val ≠ j.val := fun hh => hji (Fin.ext hh).symm
      simp only [ite_eq_right hij, Complex.ofReal_zero, mul_zero]
    · simp
  simp_rw [complex_mul_star_eq_norm_sq] at hc
  rw [integral_complex_ofReal] at hc
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hc


/-- The sharp elementary unweighted bound for a complex Chebyshev expansion.
The constant is `2d + 1`, and no real-coefficient restriction is imposed. -/
theorem norm_sq_arcsineChebyshevExpansion_le {d : ℕ} (R : ℝ) (hR : 0 < R)
    (a : Fin (d + 1) → ℂ) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    ‖arcsineChebyshevExpansion R a x‖ ^ 2 ≤ (2 * (d : ℝ) + 1) *
      (∫ y, ‖arcsineChebyshevExpansion R a y‖ ^ 2 ∂arcsineMeasure R) := by
  have hx' : x / R ∈ Icc (-1) 1 :=
    ⟨(le_div_iff₀ hR).mpr (by linarith [hx.1]), (div_le_iff₀ hR).mpr (by linarith [hx.2])⟩
  have ht (i : Fin (d + 1)) : |arcsineChebyshev R i.val x| ≤ 1 :=
    abs_chebyshev_eval_le_one i.val hx'
  have hnorm : ‖arcsineChebyshevExpansion R a x‖ ≤
      ∑ i : Fin (d + 1), ‖a i‖ * |arcsineChebyshev R i.val x| := by
    calc
      _ ≤ ∑ i : Fin (d + 1), ‖a i * (arcsineChebyshev R i.val x : ℂ)‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin (d + 1)))
    (r := fun i => ‖a i‖ * |arcsineChebyshev R i.val x|)
    (f := fun i => ‖a i‖ ^ 2 * arcsineChebyshevWeight i.val)
    (g := fun i => if i.val = 0 then (1 : ℝ) else 2)
    (fun i _ => mul_nonneg (sq_nonneg _) (by unfold arcsineChebyshevWeight; split_ifs <;> norm_num))
    (fun i _ => by split_ifs <;> norm_num) (fun i _ => by
      have htsq : |arcsineChebyshev R i.val x| ^ 2 ≤ 1 := by
        nlinarith [ht i, abs_nonneg (arcsineChebyshev R i.val x)]
      calc
        (‖a i‖ * |arcsineChebyshev R i.val x|) ^ 2 =
            ‖a i‖ ^ 2 * |arcsineChebyshev R i.val x| ^ 2 := mul_pow _ _ _
        _ ≤ ‖a i‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left htsq (sq_nonneg _)
        _ = (‖a i‖ ^ 2 * arcsineChebyshevWeight i.val) *
            (if i.val = 0 then 1 else 2) := by
          by_cases hi : i.val = 0 <;> simp [arcsineChebyshevWeight, hi])
  have hg : (∑ i : Fin (d + 1), if i.val = 0 then (1 : ℝ) else 2) = 2 * (d : ℝ) + 1 := by
    rw [Fin.sum_univ_succ]
    simp [nsmul_eq_mul]
    ring
  rw [integral_norm_sq_arcsineChebyshevExpansion R hR a]
  refine ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (abs_nonneg _))).mpr hnorm).trans ?_
  calc
    _ ≤ _ := hc
    _ = _ := by rw [hg]; ring

/-- The same elementary bound in the source's square-root form. -/
theorem norm_arcsineChebyshevExpansion_le {d : ℕ} (R : ℝ) (hR : 0 < R)
    (a : Fin (d + 1) → ℂ) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    ‖arcsineChebyshevExpansion R a x‖ ≤ Real.sqrt (2 * (d : ℝ) + 1) *
      Real.sqrt (∫ y, ‖arcsineChebyshevExpansion R a y‖ ^ 2 ∂arcsineMeasure R) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)]
  exact norm_sq_arcsineChebyshevExpansion_le R hR a hx


/-- Every complex polynomial of degree at most `d` has a finite Chebyshev
expansion on a positive-radius interval. The coefficients are complex. -/
theorem exists_arcsineChebyshevExpansion (R : ℝ) (hR : 0 < R)
    (p : Polynomial ℂ) (d : ℕ) (hp : p.natDegree ≤ d) :
    ∃ a : Fin (d + 1) → ℂ, ∀ x : ℝ, p.eval (x : ℂ) = arcsineChebyshevExpansion R a x := by
  let S := Polynomial.Chebyshev.chebyshevTSequence ℂ
  let q := p.comp (Polynomial.C (R : ℂ) * Polynomial.X)
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hq : q.natDegree ≤ d := by
    apply Polynomial.natDegree_comp_le.trans
    rw [Polynomial.natDegree_C_mul_X _ hRc, mul_one]
    exact hp
  have hset : Set.range (fun i : Fin (d + 1) => S i.val) = S '' Set.Iic d := by
    ext t
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, Nat.le_of_lt_succ i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
  have hspan := S.span_degreeLE (m := d) (fun i _ =>
    isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (S.ne_zero i)))
  have hmem : q ∈ Submodule.span ℂ (Set.range (fun i : Fin (d + 1) => S i.val)) := by
    rw [hset, hspan]
    exact Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hq)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  refine ⟨a, fun x => ?_⟩
  have hev := congrArg (fun t : Polynomial ℂ => t.eval ((x / R : ℝ) : ℂ)) ha
  change (∑ i : Fin (d + 1), a i • (Polynomial.Chebyshev.T ℂ i.val)).eval
    ((x / R : ℝ) : ℂ) = q.eval ((x / R : ℝ) : ℂ) at hev
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
    ← Polynomial.Chebyshev.complex_ofReal_eval_T] at hev
  have hcast : (R : ℂ) * ((x / R : ℝ) : ℂ) = (x : ℂ) := by
    rw [Complex.ofReal_div, mul_div_cancel₀ _ hRc]
  simp only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, hcast] at hev
  exact hev.symm

/-- The elementary unweighted interval Bernstein--Markov estimate for arbitrary
complex polynomials, in squared form with the exact constant `2d + 1`. -/
theorem norm_sq_polynomial_eval_le_arcsine (R : ℝ) (hR : 0 < R)
    (p : Polynomial ℂ) (d : ℕ) (hp : p.natDegree ≤ d) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    ‖p.eval (x : ℂ)‖ ^ 2 ≤ (2 * (d : ℝ) + 1) *
      (∫ y : ℝ, ‖p.eval (y : ℂ)‖ ^ 2 ∂arcsineMeasure R) := by
  obtain ⟨a, ha⟩ := exists_arcsineChebyshevExpansion R hR p d hp
  simpa only [← ha] using norm_sq_arcsineChebyshevExpansion_le R hR a hx

/-- The source's unweighted `sqrt (2d + 1)` estimate, without any restriction
on polynomial coefficients or roots. This does not prove its weighted upgrade. -/
theorem norm_polynomial_eval_le_arcsine (R : ℝ) (hR : 0 < R)
    (p : Polynomial ℂ) (d : ℕ) (hp : p.natDegree ≤ d) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    ‖p.eval (x : ℂ)‖ ≤ Real.sqrt (2 * (d : ℝ) + 1) *
      Real.sqrt (∫ y : ℝ, ‖p.eval (y : ℂ)‖ ^ 2 ∂arcsineMeasure R) := by
  obtain ⟨a, ha⟩ := exists_arcsineChebyshevExpansion R hR p d hp
  simpa only [← ha] using norm_arcsineChebyshevExpansion_le R hR a hx

/-- The same sharp unweighted bound for the actual complex integration measure
used by the conditional boundary framework. -/
theorem norm_polynomial_eval_le_complexArcsine (R : ℝ) (hR : 0 < R)
    (p : Polynomial ℂ) (d : ℕ) (hp : p.natDegree ≤ d) {z : ℂ} (hz : z ∈ arcsineInterval R) :
    ‖p.eval z‖ ≤ Real.sqrt (2 * (d : ℝ) + 1) *
      Real.sqrt (∫ w : ℂ, ‖p.eval w‖ ^ 2 ∂complexArcsineMeasure R) := by
  obtain ⟨x, hx, rfl⟩ := hz
  rw [complexArcsineMeasure, integral_map (f := fun w : ℂ => ‖p.eval w‖ ^ 2)
    Complex.measurable_ofReal.aemeasurable
    (by exact (p.continuous.norm.pow 2).measurable.aestronglyMeasurable)]
  exact norm_polynomial_eval_le_arcsine R hR p d hp hx


/-- Every polynomial squared norm is genuinely integrable against the explicit
real arcsine measure. -/
theorem integrable_polynomial_norm_sq_arcsine (R : ℝ) (hR : 0 < R) (p : Polynomial ℂ) :
    Integrable (fun x : ℝ => ‖p.eval (x : ℂ)‖ ^ 2) (arcsineMeasure R) :=
  integrable_arcsine_of_continuousOn R hR
    (((p.continuous.comp Complex.continuous_ofReal).norm.pow 2).continuousOn)

/-- Every polynomial squared norm is genuinely integrable against the exact
complex integration measure appearing in the unweighted estimate. -/
theorem integrable_polynomial_norm_sq_complexArcsine (R : ℝ) (hR : 0 < R) (p : Polynomial ℂ) :
    Integrable (fun z : ℂ => ‖p.eval z‖ ^ 2) (complexArcsineMeasure R) := by
  exact (integrable_map_measure
    (show AEStronglyMeasurable (fun z : ℂ => ‖p.eval z‖ ^ 2) (complexArcsineMeasure R) from
      (p.continuous.norm.pow 2).measurable.aestronglyMeasurable)
    Complex.measurable_ofReal.aemeasurable).mpr (integrable_polynomial_norm_sq_arcsine R hR p)

end HeatFlow
