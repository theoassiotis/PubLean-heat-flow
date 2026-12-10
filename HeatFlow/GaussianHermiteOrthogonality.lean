module

public import HeatFlow.PolynomialHermite
public import HeatFlow.GaussianStein
public import HeatFlow.GaussianEllipticCoefficients
public import HeatFlow.GaussianEllipticDensity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Polynomial

namespace HeatFlow

/-- The precise finite polynomial Stein identity; the constructed Gaussian laws supply it. -/
def HasPolynomialSteinIdentity (μ : Measure ℂ) (κ σ : ℂ) : Prop :=
  ∀ p q : Polynomial ℂ,
    (∫ z, z * p.eval z * star (q.eval z) ∂μ) =
      κ * (∫ z, p.derivative.eval z * star (q.eval z) ∂μ) +
      σ * (∫ z, p.eval z * star (q.derivative.eval z) ∂μ)

private theorem hermite_inner_succ (μ : Measure ℂ) (N : Size) (c σ : ℂ)
    (hI : ∀ p q : Polynomial ℂ, Integrable (fun z => p.eval z * star (q.eval z)) μ)
    (hS : HasPolynomialSteinIdentity μ (c / (N : ℕ)) σ) (k l : ℕ) :
    (∫ z, (heatHermite N c (k + 1)).eval z * star ((heatHermite N c l).eval z) ∂μ) =
      σ * (∫ z, (heatHermite N c k).eval z *
        star ((heatHermite N c l).derivative.eval z) ∂μ) := by
  have hpoint (z : ℂ) :
      (heatHermite N c (k + 1)).eval z * star ((heatHermite N c l).eval z) =
      z * (heatHermite N c k).eval z * star ((heatHermite N c l).eval z) -
      (c / (N : ℕ)) * ((heatHermite N c k).derivative.eval z *
        star ((heatHermite N c l).eval z)) := by
    rw [heatHermite_succ]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have h1 : Integrable (fun z => z * (heatHermite N c k).eval z *
      star ((heatHermite N c l).eval z)) μ := by
    apply (hI (Polynomial.X * heatHermite N c k) (heatHermite N c l)).congr
    filter_upwards [] with z
    rw [Polynomial.eval_mul, Polynomial.eval_X]
  have h2 : Integrable (fun z => (c / (N : ℕ)) *
      ((heatHermite N c k).derivative.eval z * star ((heatHermite N c l).eval z))) μ :=
    (hI (heatHermite N c k).derivative (heatHermite N c l)).const_mul _
  simp_rw [hpoint]
  rw [integral_sub h1 h2, integral_const_mul, hS]
  ring

/-- Orthogonality follows algebraically from the exact Stein identity and finite moments. -/
theorem integral_heatHermite_mul_star_of_stein (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (N : Size) (c σ : ℂ)
    (hI : ∀ p q : Polynomial ℂ, Integrable (fun z => p.eval z * star (q.eval z)) μ)
    (hS : HasPolynomialSteinIdentity μ (c / (N : ℕ)) σ) (k l : ℕ) :
    (∫ z, (heatHermite N c k).eval z * star ((heatHermite N c l).eval z) ∂μ) =
      if k = l then (k.factorial : ℂ) * σ ^ k else 0 := by
  have hleft (n : ℕ) :
      (∫ z, (heatHermite N c (n + 1)).eval z * star ((heatHermite N c 0).eval z) ∂μ) = 0 := by
    rw [hermite_inner_succ μ N c σ hI hS]
    simp
  have hright (n : ℕ) :
      (∫ z, (heatHermite N c 0).eval z * star ((heatHermite N c (n + 1)).eval z) ∂μ) = 0 := by
    have hm : (∫ z, (heatHermite N c (n + 1)).eval z ∂μ) = 0 := by
      simpa only [heatHermite_zero, Polynomial.eval_one, star_one, mul_one] using hleft n
    simp only [heatHermite_zero, Polynomial.eval_one, one_mul]
    have hc : (∫ z, star ((heatHermite N c (n + 1)).eval z) ∂μ) =
        star (∫ z, (heatHermite N c (n + 1)).eval z ∂μ) := integral_conj
    rw [hc, hm, star_zero]
  have hboth (n m : ℕ) :
      (∫ z, (heatHermite N c (n + 1)).eval z * star ((heatHermite N c (m + 1)).eval z) ∂μ) =
      σ * (m + 1 : ℂ) *
        (∫ z, (heatHermite N c n).eval z * star ((heatHermite N c m).eval z) ∂μ) := by
    rw [hermite_inner_succ μ N c σ hI hS]
    have hp (z : ℂ) : (heatHermite N c n).eval z *
        star ((heatHermite N c (m + 1)).derivative.eval z) =
        (m + 1 : ℂ) * ((heatHermite N c n).eval z * star ((heatHermite N c m).eval z)) := by
      rw [heatHermite_derivative_succ]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, star_mul, star_add, star_natCast, star_one]
      ring
    simp_rw [hp]
    rw [integral_const_mul]
    ring
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => simp
    | succ l => simpa using hright l
  | succ k ih =>
    cases l with
    | zero => simpa using hleft k
    | succ l =>
      rw [hboth, ih l]
      by_cases he : k = l
      · subst l
        simp only [ite_true, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, pow_succ]
        ring
      · simp only [he, Nat.succ_inj, ite_false, mul_zero]

/-- Every mixed polynomial product is integrable under the constructed elliptic Gaussian. -/
theorem integrable_ellipticScalarGaussian_polynomial_mul_star (σ : ℝ) (κ : ℂ)
    (p q : Polynomial ℂ) :
    Integrable (fun z => p.eval z * star (q.eval z)) (ellipticScalarGaussian σ κ) := by
  unfold ellipticScalarGaussian
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact integrable_standardComplexGaussian_linear_polynomial_mul_star
    (ellipticScalarA σ κ : ℂ) (ellipticScalarB σ κ) p q

/-- The checked coefficients supply the precise Stein law, with no assumed moments. -/
theorem ellipticScalarGaussian_polynomial_stein (σ : ℝ) (κ : ℂ) (h : ‖κ‖ < σ) :
    HasPolynomialSteinIdentity (ellipticScalarGaussian σ κ) κ (σ : ℂ) := by
  intro p q
  have hp := integral_standardComplexGaussian_map_linear_stein
    (ellipticScalarA σ κ : ℂ) (ellipticScalarB σ κ) p q
  rw [ellipticScalar_pseudocovariance σ κ h, ellipticScalar_variance σ κ h] at hp
  exact hp

/-- Eq. (18) under the actual centered Gaussian with total variance v/N and pseudo c/N. -/
theorem integral_ellipticScalarGaussian_heatHermite (N : Size) (v : ℝ) (c : ℂ)
    (h : ‖c‖ < v) (k l : ℕ) :
    (∫ z, (heatHermite N c k).eval z * star ((heatHermite N c l).eval z)
      ∂ellipticScalarGaussian (v / (N : ℕ)) (c / (N : ℕ))) =
      if k = l then (k.factorial : ℂ) * ((v : ℂ) / (N : ℕ)) ^ k else 0 := by
  have hd := ellipticScalar_admissible_div_size N v c h
  have hp := integral_heatHermite_mul_star_of_stein
    (ellipticScalarGaussian (v / (N : ℕ)) (c / (N : ℕ))) N c
    (Complex.ofReal (v / (N : ℕ)))
    (integrable_ellipticScalarGaussian_polynomial_mul_star _ _)
    (ellipticScalarGaussian_polynomial_stein _ _ hd) k l
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using hp

/-- Shifted Eq. (18), with a single common complex mean. -/
theorem integral_ellipticScalarGaussian_translate_heatHermite (N : Size) (v : ℝ) (c a : ℂ)
    (h : ‖c‖ < v) (k l : ℕ) :
    (∫ z, (heatHermite N c k).eval (z - a) * star ((heatHermite N c l).eval (z - a))
      ∂(ellipticScalarGaussian (v / (N : ℕ)) (c / (N : ℕ))).map (fun z : ℂ => a + z)) =
      if k = l then (k.factorial : ℂ) * ((v : ℂ) / (N : ℕ)) ^ k else 0 := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [add_sub_cancel_left]
  exact integral_ellipticScalarGaussian_heatHermite N v c h k l

/-- The literal density-normalized orthogonality identity of Eq. (18). -/
theorem integral_elliptic_density_heatHermite (N : Size) (v : ℝ) (c a : ℂ)
    (h : ‖c‖ < v) (k l : ℕ) :
    (∫ z : ℂ, (heatHermite N c k).eval (z - a) * star ((heatHermite N c l).eval (z - a))
      ∂volume.withDensity (fun z : ℂ => ENNReal.ofReal
        (((N : ℕ) : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c‖ ^ 2)) *
          Real.exp (-((N : ℕ) : ℝ) *
            (v * ‖z - a‖ ^ 2 - (star c * (z - a) ^ 2).re) / (v ^ 2 - ‖c‖ ^ 2))))) =
      if k = l then (k.factorial : ℂ) * ((v : ℂ) / (N : ℕ)) ^ k else 0 := by
  rw [← ellipticScalarGaussian_translate_density_variance N v c a h]
  exact integral_ellipticScalarGaussian_translate_heatHermite N v c a h k l

end HeatFlow
