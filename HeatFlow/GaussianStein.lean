module

public import HeatFlow.GaussianPolynomialMoments
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring

/-!
Polynomial integration by parts for the canonical circular complex Gaussian.
The identities are derived from checked mixed moments; they introduce no
Gaussian moment hypotheses or independence assumptions.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OV.MatrixModel
open scoped ENNReal NNReal

namespace HeatFlow

/-- Evaluation of two formal variables at `z` and its complex conjugate. -/
def circularBivariateEval (z : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval ![z, star z]

@[simp] theorem circularBivariateEval_C (z c : ℂ) :
    circularBivariateEval z (MvPolynomial.C c) = c := by
  simp [circularBivariateEval]

@[simp] theorem circularBivariateEval_X_zero (z : ℂ) :
    circularBivariateEval z (MvPolynomial.X (0 : Fin 2)) = z := by
  simp [circularBivariateEval]

@[simp] theorem circularBivariateEval_X_one (z : ℂ) :
    circularBivariateEval z (MvPolynomial.X (1 : Fin 2)) = star z := by
  simp [circularBivariateEval]

private theorem circularBivariateEval_monomial (z : ℂ) (d : Fin 2 →₀ ℕ) (c : ℂ) :
    circularBivariateEval z (MvPolynomial.monomial d c) =
      c * (z ^ d 0 * star (z ^ d 1)) := by
  simp [circularBivariateEval, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype, Fin.prod_univ_two, star_pow]

@[simp] theorem circularBivariateEval_add (z : ℂ) (P Q : MvPolynomial (Fin 2) ℂ) :
    circularBivariateEval z (P + Q) = circularBivariateEval z P + circularBivariateEval z Q :=
  (circularBivariateEval z).map_add P Q

@[simp] theorem circularBivariateEval_mul (z : ℂ) (P Q : MvPolynomial (Fin 2) ℂ) :
    circularBivariateEval z (P * Q) = circularBivariateEval z P * circularBivariateEval z Q :=
  (circularBivariateEval z).map_mul P Q

/-- Every polynomial in a circular Gaussian and its conjugate is integrable. -/
theorem integrable_standardComplexGaussian_bivariate (P : MvPolynomial (Fin 2) ℂ) :
    Integrable (fun z : ℂ => circularBivariateEval z P) standardComplexGaussian := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    simp_rw [circularBivariateEval_monomial]
    exact (integrable_standardComplexGaussian_monomial (d 0) (d 1)).const_mul c
  | add P Q hP hQ =>
    exact (hP.add hQ).congr (Filter.Eventually.of_forall
      (fun z => (circularBivariateEval_add z P Q).symm))

private theorem integrable_z_mul_bivariate (P : MvPolynomial (Fin 2) ℂ) :
    Integrable (fun z : ℂ => z * circularBivariateEval z P) standardComplexGaussian := by
  apply (integrable_standardComplexGaussian_bivariate (MvPolynomial.X (0 : Fin 2) * P)).congr
  filter_upwards [] with z
  rw [circularBivariateEval_mul, circularBivariateEval_X_zero]

private theorem integrable_star_z_mul_bivariate (P : MvPolynomial (Fin 2) ℂ) :
    Integrable (fun z : ℂ => star z * circularBivariateEval z P) standardComplexGaussian := by
  apply (integrable_standardComplexGaussian_bivariate (MvPolynomial.X (1 : Fin 2) * P)).congr
  filter_upwards [] with z
  rw [circularBivariateEval_mul, circularBivariateEval_X_one]

private theorem circular_moment_succ_left (k l : ℕ) :
    (∫ z : ℂ, z ^ (k + 1) * star (z ^ l) ∂standardComplexGaussian) =
      (l : ℂ) * ∫ z : ℂ, z ^ k * star (z ^ (l - 1)) ∂standardComplexGaussian := by
  rw [integral_standardComplexGaussian_monomial, integral_standardComplexGaussian_monomial]
  cases l with
  | zero => simp
  | succ l =>
    by_cases h : k = l
    · subst l
      simp [Nat.factorial_succ, Nat.cast_mul]
    · simp [h]

private theorem circular_moment_succ_right (k l : ℕ) :
    (∫ z : ℂ, z ^ k * star (z ^ (l + 1)) ∂standardComplexGaussian) =
      (k : ℂ) * ∫ z : ℂ, z ^ (k - 1) * star (z ^ l) ∂standardComplexGaussian := by
  rw [integral_standardComplexGaussian_monomial, integral_standardComplexGaussian_monomial]
  cases k with
  | zero => simp
  | succ k =>
    by_cases h : k = l
    · subst l
      simp [Nat.factorial_succ, Nat.cast_mul]
    · simp [h]

/-- Circular Gaussian integration by parts: multiplication by `z` is adjoint
  to differentiation in the conjugate formal variable. -/
theorem integral_standardComplexGaussian_bivariate_stein_z (P : MvPolynomial (Fin 2) ℂ) :
    (∫ z : ℂ, z * circularBivariateEval z P ∂standardComplexGaussian) =
      ∫ z : ℂ, circularBivariateEval z (MvPolynomial.pderiv (1 : Fin 2) P)
        ∂standardComplexGaussian := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have hleft : (fun z : ℂ => z * circularBivariateEval z (MvPolynomial.monomial d c)) =
        (fun z : ℂ => c * (z ^ (d 0 + 1) * star (z ^ d 1))) := by
      funext z
      rw [circularBivariateEval_monomial, pow_succ]
      ring
    rw [hleft, integral_const_mul, circular_moment_succ_left]
    simp only [MvPolynomial.pderiv_monomial, circularBivariateEval_monomial,
      Finsupp.tsub_apply, Finsupp.single_apply]
    simp only [Fin.reduceEq, ite_false, ite_true, Nat.sub_zero]
    rw [integral_const_mul]
    ring
  | add P Q hP hQ =>
    simp only [map_add, mul_add]
    rw [integral_add (integrable_z_mul_bivariate P) (integrable_z_mul_bivariate Q),
      integral_add (integrable_standardComplexGaussian_bivariate _)
        (integrable_standardComplexGaussian_bivariate _), hP, hQ]

/-- The conjugate circular integration-by-parts identity. -/
theorem integral_standardComplexGaussian_bivariate_stein_star (P : MvPolynomial (Fin 2) ℂ) :
    (∫ z : ℂ, star z * circularBivariateEval z P ∂standardComplexGaussian) =
      ∫ z : ℂ, circularBivariateEval z (MvPolynomial.pderiv (0 : Fin 2) P)
        ∂standardComplexGaussian := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have hleft : (fun z : ℂ => star z * circularBivariateEval z (MvPolynomial.monomial d c)) =
        (fun z : ℂ => c * (z ^ d 0 * star (z ^ (d 1 + 1)))) := by
      funext z
      rw [circularBivariateEval_monomial, pow_succ, star_mul]
      ring
    rw [hleft, integral_const_mul, circular_moment_succ_right]
    simp only [MvPolynomial.pderiv_monomial, circularBivariateEval_monomial,
      Finsupp.tsub_apply, Finsupp.single_apply]
    simp only [Fin.reduceEq, ite_false, ite_true, Nat.sub_zero]
    rw [integral_const_mul]
    ring
  | add P Q hP hQ =>
    simp only [map_add, mul_add]
    rw [integral_add (integrable_star_z_mul_bivariate P) (integrable_star_z_mul_bivariate Q),
      integral_add (integrable_standardComplexGaussian_bivariate _)
        (integrable_standardComplexGaussian_bivariate _), hP, hQ]

private def linearBivariate (α β : ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1

private theorem circularBivariateEval_linear (z α β : ℂ) :
    circularBivariateEval z (linearBivariate α β) = α * z + β * star z := by
  simp [linearBivariate]

private theorem circularBivariateEval_aeval (z : ℂ) (W : MvPolynomial (Fin 2) ℂ)
    (p : Polynomial ℂ) :
    circularBivariateEval z (Polynomial.aeval W p) = p.eval (circularBivariateEval z W) := by
  have h := congrArg (fun f : Polynomial ℂ →ₐ[ℂ] ℂ => f p)
    (Polynomial.aeval_algHom (circularBivariateEval z) W)
  exact h.symm

private theorem circularBivariateEval_star_aeval (z α β : ℂ) (q : Polynomial ℂ) :
    circularBivariateEval z (Polynomial.aeval (linearBivariate (star β) (star α))
      (q.map (starRingEnd ℂ))) = star (q.eval (α * z + β * star z)) := by
  rw [circularBivariateEval_aeval, circularBivariateEval_linear]
  have hs : star β * z + star α * star z = star (α * z + β * star z) := by
    rw [star_add, star_mul, star_mul, star_star]
    ring
  rw [hs]
  exact Polynomial.eval_map_apply (f := starRingEnd ℂ) (p := q) _

private def mixedBivariate (α β : ℂ) (p q : Polynomial ℂ) : MvPolynomial (Fin 2) ℂ :=
  Polynomial.aeval (linearBivariate α β) p *
    Polynomial.aeval (linearBivariate (star β) (star α)) (q.map (starRingEnd ℂ))

private theorem circularBivariateEval_mixed (z α β : ℂ) (p q : Polynomial ℂ) :
    circularBivariateEval z (mixedBivariate α β p q) =
      p.eval (α * z + β * star z) * star (q.eval (α * z + β * star z)) := by
  rw [mixedBivariate, circularBivariateEval_mul, circularBivariateEval_aeval,
    circularBivariateEval_linear, circularBivariateEval_star_aeval]

/-- Polynomial products in an arbitrary real-linear image of a circular Gaussian are integrable. -/
theorem integrable_standardComplexGaussian_linear_polynomial_mul_star (α β : ℂ)
    (p q : Polynomial ℂ) :
    Integrable (fun z : ℂ => p.eval (α * z + β * star z) *
      star (q.eval (α * z + β * star z))) standardComplexGaussian := by
  apply (integrable_standardComplexGaussian_bivariate (mixedBivariate α β p q)).congr
  filter_upwards [] with z
  exact circularBivariateEval_mixed z α β p q

theorem integrable_standardComplexGaussian_linear_mul_polynomial_mul_star (α β : ℂ)
    (p q : Polynomial ℂ) :
    Integrable (fun z : ℂ => (α * z + β * star z) * p.eval (α * z + β * star z) *
      star (q.eval (α * z + β * star z))) standardComplexGaussian := by
  apply (integrable_standardComplexGaussian_linear_polynomial_mul_star α β
    (Polynomial.X * p) q).congr
  filter_upwards [] with z
  rw [Polynomial.eval_mul, Polynomial.eval_X]

/-- A linear combination of the two circular integration-by-parts identities. -/
theorem integral_standardComplexGaussian_bivariate_stein_linear (α β : ℂ)
    (P : MvPolynomial (Fin 2) ℂ) :
    (∫ z : ℂ, (α * z + β * star z) * circularBivariateEval z P ∂standardComplexGaussian) =
      ∫ z : ℂ, circularBivariateEval z
        (MvPolynomial.C α * MvPolynomial.pderiv (1 : Fin 2) P +
          MvPolynomial.C β * MvPolynomial.pderiv (0 : Fin 2) P) ∂standardComplexGaussian := by
  have hleft : (fun z : ℂ => (α * z + β * star z) * circularBivariateEval z P) =
      (fun z : ℂ => α * (z * circularBivariateEval z P) +
        β * (star z * circularBivariateEval z P)) := by
    funext z
    ring
  rw [hleft, integral_add ((integrable_z_mul_bivariate P).const_mul α)
    ((integrable_star_z_mul_bivariate P).const_mul β), integral_const_mul,
    integral_const_mul, integral_standardComplexGaussian_bivariate_stein_z,
    integral_standardComplexGaussian_bivariate_stein_star]
  simp_rw [circularBivariateEval_add, circularBivariateEval_mul, circularBivariateEval_C]
  rw [integral_add ((integrable_standardComplexGaussian_bivariate _).const_mul α)
      ((integrable_standardComplexGaussian_bivariate _).const_mul β),
    integral_const_mul, integral_const_mul]

private theorem mixedBivariate_stein_derivative (α β : ℂ) (p q : Polynomial ℂ) :
    MvPolynomial.C α * MvPolynomial.pderiv (1 : Fin 2) (mixedBivariate α β p q) +
      MvPolynomial.C β * MvPolynomial.pderiv (0 : Fin 2) (mixedBivariate α β p q) =
    MvPolynomial.C (2 * α * β) * mixedBivariate α β p.derivative q +
      MvPolynomial.C (α * star α + β * star β) * mixedBivariate α β p q.derivative := by
  have htwo : (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin 2) ℂ) = 2 :=
    map_ofNat MvPolynomial.C 2
  simp [mixedBivariate, linearBivariate, Derivation.map_aeval, Polynomial.derivative_map,
    smul_eq_mul, htwo]; ring

/-- Gaussian polynomial Stein identity for `X = α Z + β conjugate Z`.
Its pseudocovariance is `2αβ` and total variance is `|α|² + |β|²`. -/
theorem integral_standardComplexGaussian_linear_stein (α β : ℂ) (p q : Polynomial ℂ) :
    (∫ z : ℂ, (α * z + β * star z) * p.eval (α * z + β * star z) *
      star (q.eval (α * z + β * star z)) ∂standardComplexGaussian) =
    (2 * α * β) *
      (∫ z : ℂ, p.derivative.eval (α * z + β * star z) *
        star (q.eval (α * z + β * star z)) ∂standardComplexGaussian) +
    ((Complex.normSq α + Complex.normSq β : ℝ) : ℂ) *
      (∫ z : ℂ, p.eval (α * z + β * star z) *
        star (q.derivative.eval (α * z + β * star z)) ∂standardComplexGaussian) := by
  have h := integral_standardComplexGaussian_bivariate_stein_linear α β
    (mixedBivariate α β p q)
  rw [mixedBivariate_stein_derivative] at h
  simp_rw [circularBivariateEval_add, circularBivariateEval_mul, circularBivariateEval_C] at h
  rw [integral_add
      ((integrable_standardComplexGaussian_bivariate
        (mixedBivariate α β p.derivative q)).const_mul (2 * α * β))
      ((integrable_standardComplexGaussian_bivariate
        (mixedBivariate α β p q.derivative)).const_mul (α * star α + β * star β)),
    integral_const_mul, integral_const_mul] at h
  simp_rw [circularBivariateEval_mixed] at h
  have hρ : α * star α + β * star β =
      ((Complex.normSq α + Complex.normSq β : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_add]
  simpa only [hρ, mul_assoc] using h

/-- The same Stein identity stated directly under the pushforward Gaussian law. -/
theorem integral_standardComplexGaussian_map_linear_stein (α β : ℂ) (p q : Polynomial ℂ) :
    (∫ w : ℂ, w * p.eval w * star (q.eval w)
      ∂standardComplexGaussian.map (fun z : ℂ => α * z + β * star z)) =
    (2 * α * β) *
      (∫ w : ℂ, p.derivative.eval w * star (q.eval w)
        ∂standardComplexGaussian.map (fun z : ℂ => α * z + β * star z)) +
    ((Complex.normSq α + Complex.normSq β : ℝ) : ℂ) *
      (∫ w : ℂ, p.eval w * star (q.derivative.eval w)
        ∂standardComplexGaussian.map (fun z : ℂ => α * z + β * star z)) := by
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  exact integral_standardComplexGaussian_linear_stein α β p q

end HeatFlow
