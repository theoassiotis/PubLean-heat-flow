module

public import HeatFlow.ArcsineChebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
A safe global complex-polynomial derivative bound on a real interval, using
finite complex Chebyshev expansions. The degree dependence is cubic rather
than the sharp quadratic Markov constant; it suffices for polynomial-rate
local control for weighted Bernstein--Markov estimates. No weighted
estimate or deterministic zero-extremality criterion is asserted here.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Polynomial
open scoped ENNReal Topology

namespace HeatFlow

theorem hasDerivAt_arcsineChebyshev (R : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (arcsineChebyshev R n)
      ((Polynomial.Chebyshev.T ℝ n).derivative.eval (x / R) / R) x := by
  have hd := ((Polynomial.Chebyshev.T ℝ n).hasDerivAt (x / R)).comp x
    ((hasDerivAt_id x).div_const R)
  convert hd using 1
  · rfl
  · simp only [div_eq_mul_inv, one_mul]

theorem hasDerivAt_arcsineChebyshevExpansion {d : ℕ} (R : ℝ)
    (a : Fin (d + 1) → ℂ) (x : ℝ) :
    HasDerivAt (arcsineChebyshevExpansion R a)
      (∑ i : Fin (d + 1), a i *
        (((Polynomial.Chebyshev.T ℝ i.val).derivative.eval (x / R) / R : ℝ) : ℂ)) x := by
  have hd := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => ((hasDerivAt_arcsineChebyshev R i.val x).ofReal_comp).const_mul (a i))
  convert hd using 1
  funext y
  simp only [Finset.sum_apply]
  rfl

/-- A safe coefficient bound for a complex Chebyshev expansion of a polynomial
uniformly bounded by `B` on the interval. -/
theorem norm_arcsineChebyshev_coefficient_le {d : ℕ} (R : ℝ) (hR : 0 < R)
    (p : Polynomial ℂ) (a : Fin (d + 1) → ℂ)
    (ha : ∀ x : ℝ, p.eval (x : ℂ) = arcsineChebyshevExpansion R a x)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x ∈ Icc (-R) R, ‖p.eval (x : ℂ)‖ ≤ B)
    (i : Fin (d + 1)) : ‖a i‖ ≤ 2 * B := by
  have := arcsineMeasure_probability R hR
  have hsupp : ∀ᵐ x ∂arcsineMeasure R, x ∈ Icc (-R) R := by
    have hh : ∀ᵐ x ∂arcsineMeasure R, x ∈ (arcsineMeasure R).support :=
      (arcsineMeasure R).support_mem_ae
    simpa only [support_arcsineMeasure R hR] using hh
  have hint : Integrable (fun x => ‖arcsineChebyshevExpansion R a x‖ ^ 2) (arcsineMeasure R) := by
    simpa only [ha] using integrable_polynomial_norm_sq_arcsine R hR p
  have hs : (∑ j : Fin (d + 1), ‖a j‖ ^ 2 * arcsineChebyshevWeight j.val) ≤ B ^ 2 := by
    rw [← integral_norm_sq_arcsineChebyshevExpansion R hR a]
    have hh := integral_mono_ae hint (integrable_const (B ^ 2)) (hsupp.mono fun x hx => by
      change ‖arcsineChebyshevExpansion R a x‖ ^ 2 ≤ B ^ 2
      rw [← ha x]
      exact (sq_le_sq₀ (norm_nonneg _) hB).mpr (hb x hx))
    simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] using hh
  have hi : ‖a i‖ ^ 2 * arcsineChebyshevWeight i.val ≤ B ^ 2 :=
    (Finset.single_le_sum (f := fun j : Fin (d + 1) => ‖a j‖ ^ 2 * arcsineChebyshevWeight j.val)
      (fun j _ => mul_nonneg (sq_nonneg ‖a j‖)
        (by unfold arcsineChebyshevWeight; split_ifs <;> norm_num)) (Finset.mem_univ i)).trans hs
  by_cases hz : i.val = 0 <;> simp [arcsineChebyshevWeight, hz] at hi <;>
    nlinarith [norm_nonneg (a i)]

/-- A global derivative bound for arbitrary complex coefficients on `[-R,R]`.
The deliberately safe degree factor is `2(d+1)d²`. -/
theorem norm_derivative_eval_le_symmetricInterval (R : ℝ) (hR : 0 < R)
    (p : Polynomial ℂ) (d : ℕ) (hp : p.natDegree ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ Icc (-R) R, ‖p.eval (x : ℂ)‖ ≤ B) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    ‖p.derivative.eval (x : ℂ)‖ ≤ 2 * ((d : ℝ) + 1) * (d : ℝ) ^ 2 / R * B := by
  obtain ⟨a, ha⟩ := exists_arcsineChebyshevExpansion R hR p d hp
  have hpa := (p.hasDerivAt (x : ℂ)).comp_ofReal
  simp only [ha] at hpa
  have hder := hpa.unique (hasDerivAt_arcsineChebyshevExpansion R a x)
  have hx' : |x / R| ≤ 1 := abs_le.mpr
    ⟨(le_div_iff₀ hR).mpr (by linarith [hx.1]), (div_le_iff₀ hR).mpr (by linarith [hx.2])⟩
  have hT (i : Fin (d + 1)) :
      ‖(((Polynomial.Chebyshev.T ℝ i.val).derivative.eval (x / R) / R : ℝ) : ℂ)‖ ≤
        (d : ℝ) ^ 2 / R := by
    have ht := Polynomial.Chebyshev.abs_iterate_derivative_T_real_le (i.val : ℤ) 1 hx'
    simp only [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one, Int.cast_natCast] at ht
    have hid : (i.val : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hs : (i.val : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by exact (sq_le_sq₀ (by positivity) (by positivity)).mpr hid
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hR]
    exact (div_le_div_iff_of_pos_right hR).mpr (ht.trans hs)
  rw [hder]
  calc
    _ ≤ ∑ i : Fin (d + 1), ‖a i *
        (((Polynomial.Chebyshev.T ℝ i.val).derivative.eval (x / R) / R : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (d + 1), (2 * B) * ((d : ℝ) ^ 2 / R) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_arcsineChebyshev_coefficient_le R hR p a ha hB hb i) (hT i)
        (norm_nonneg _) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]; ring

end HeatFlow
