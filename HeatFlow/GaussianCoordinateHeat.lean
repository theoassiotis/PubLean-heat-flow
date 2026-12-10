module

public import HeatFlow.GaussianProductPolynomialMoments
public import HeatFlow.GaussianPolynomialNormTransfer
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
noncomputable section

open MeasureTheory

namespace HeatFlow

variable {ι : Type*}

/-- Freeze all `some` coordinates and regard `none` as the univariate variable. -/
def coordinatePolynomial (p : MvPolynomial (Option ι) ℂ) (y : ι → ℂ) : Polynomial ℂ :=
  (MvPolynomial.optionEquivLeft ℂ ι p).map (MvPolynomial.eval y)

/-- Finite heat flow in the distinguished `none` coordinate. The finite cutoff
is computed before specializing the other coordinates. -/
def coordinateHeat (N : Size) (t : ℂ) (p : MvPolynomial (Option ι) ℂ) :
    MvPolynomial (Option ι) ℂ :=
  (MvPolynomial.optionEquivLeft ℂ ι).symm
    (∑ k ∈ Finset.range ((MvPolynomial.optionEquivLeft ℂ ι p).natDegree / 2 + 1),
      Polynomial.C (MvPolynomial.C ((t / (2 * (N : ℕ) : ℂ)) ^ k / (k.factorial : ℂ))) *
        Polynomial.derivative^[2 * k] (MvPolynomial.optionEquivLeft ℂ ι p))

/-- Specialization of the other coordinates commutes with the scalar
heat flow, even when specialization lowers the degree. -/
theorem coordinatePolynomial_coordinateHeat (N : Size) (t : ℂ)
    (p : MvPolynomial (Option ι) ℂ) (y : ι → ℂ) :
    coordinatePolynomial (coordinateHeat N t p) y = heat N t (coordinatePolynomial p y) := by
  have hd : (coordinatePolynomial p y).natDegree ≤
      (MvPolynomial.optionEquivLeft ℂ ι p).natDegree := Polynomial.natDegree_map_le
  rw [heat_eq_sum_range N t (coordinatePolynomial p y)
    ((MvPolynomial.optionEquivLeft ℂ ι p).natDegree / 2 + 1)
    (Nat.add_le_add_right (Nat.div_le_div_right hd) 1)]
  simp only [coordinatePolynomial, coordinateHeat, AlgEquiv.apply_symm_apply,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, MvPolynomial.eval_C,
    Polynomial.iterate_derivative_map]

/-- Evaluation in all coordinates agrees with evaluation of the frozen univariate polynomial. -/
theorem eval_eq_coordinatePolynomial_eval (p : MvPolynomial (Option ι) ℂ)
    (y : ι → ℂ) (z : ℂ) :
    MvPolynomial.eval (fun i => i.elim z y) p = (coordinatePolynomial p y).eval z :=
  MvPolynomial.optionEquivLeft_elim_eval ℂ ι y z p

/-- Pointwise evaluation form of the coordinate-heat commutation theorem. -/
theorem eval_coordinateHeat (N : Size) (t : ℂ)
    (p : MvPolynomial (Option ι) ℂ) (y : ι → ℂ) (z : ℂ) :
    MvPolynomial.eval (fun i => i.elim z y) (coordinateHeat N t p) =
      (heat N t (coordinatePolynomial p y)).eval z := by
  rw [eval_eq_coordinatePolynomial_eval, coordinatePolynomial_coordinateHeat]

/-- The distinguished partial derivative is ordinary differentiation under the
standard `Option` polynomial equivalence. -/
theorem optionEquivLeft_pderiv_none (p : MvPolynomial (Option ι) ℂ) :
    MvPolynomial.optionEquivLeft ℂ ι (MvPolynomial.pderiv none p) =
      (MvPolynomial.optionEquivLeft ℂ ι p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | none => simp [hp, Polynomial.derivative_mul, mul_comm]
    | some i => simp [hp, Polynomial.derivative_mul, mul_comm]

/-- Iterated distinguished partial derivatives are transported to ordinary derivatives. -/
theorem optionEquivLeft_iterate_pderiv_none (p : MvPolynomial (Option ι) ℂ) (k : ℕ) :
    MvPolynomial.optionEquivLeft ℂ ι ((MvPolynomial.pderiv none)^[k] p) =
      Polynomial.derivative^[k] (MvPolynomial.optionEquivLeft ℂ ι p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', optionEquivLeft_pderiv_none, ih,
      Function.iterate_succ_apply']

/-- Coordinate heat is exactly the finite series in the distinguished partial
derivative; its cutoff is the degree in that coordinate. -/
theorem coordinateHeat_eq_sum_pderiv (N : Size) (t : ℂ)
    (p : MvPolynomial (Option ι) ℂ) :
    coordinateHeat N t p =
      ∑ k ∈ Finset.range (p.degreeOf none / 2 + 1),
        MvPolynomial.C ((t / (2 * (N : ℕ) : ℂ)) ^ k / (k.factorial : ℂ)) *
          (MvPolynomial.pderiv none)^[2 * k] p := by
  apply (MvPolynomial.optionEquivLeft ℂ ι).injective
  simp only [coordinateHeat, AlgEquiv.apply_symm_apply, map_sum, map_mul,
    MvPolynomial.optionEquivLeft_C, optionEquivLeft_iterate_pderiv_none,
    MvPolynomial.natDegree_optionEquivLeft]

/-- Actual product Gaussian norm transfer when the covariance of just the
`none` coordinate changes. All remaining coordinate laws stay fixed, and the
product-integrability needed for Fubini is supplied by Gaussian moments. -/
theorem integral_ellipticProductGaussian_coordinateHeat_norm_sq [Fintype ι]
    (N : Size) (v : ℝ) (c₀ c₁ : ℂ) (h₀ : ‖c₀‖ < v) (h₁ : ‖c₁‖ < v)
    (σ : ι → ℝ) (κ : ι → ℂ) (p : MvPolynomial (Option ι) ℂ) :
    (∫ x : ℂ × (ι → ℂ),
      ‖MvPolynomial.eval (fun i => i.elim x.1 x.2) (coordinateHeat N (c₀ - c₁) p)‖ ^ 2
      ∂(ellipticScalarGaussian (v / (N : ℕ)) (c₁ / (N : ℕ))).prod
        (ellipticProductGaussian σ κ)) =
    ∫ x : ℂ × (ι → ℂ), ‖MvPolynomial.eval (fun i => i.elim x.1 x.2) p‖ ^ 2
      ∂(ellipticScalarGaussian (v / (N : ℕ)) (c₀ / (N : ℕ))).prod
        (ellipticProductGaussian σ κ) := by
  rw [integral_prod_symm _ (integrable_ellipticProductGaussian_option_norm_sq
      (v / (N : ℕ)) (c₁ / (N : ℕ)) σ κ (coordinateHeat N (c₀ - c₁) p)),
    integral_prod_symm _ (integrable_ellipticProductGaussian_option_norm_sq
      (v / (N : ℕ)) (c₀ / (N : ℕ)) σ κ p)]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [eval_eq_coordinatePolynomial_eval, coordinatePolynomial_coordinateHeat]
  exact integral_ellipticScalarGaussian_heat_norm_sq N v c₀ c₁ h₀ h₁
    (coordinatePolynomial p y)

/-- The same concrete one-coordinate norm isometry, stated directly on the
`Option`-indexed finite product of scalar Gaussian measures. -/
theorem integral_ellipticProductGaussian_coordinateHeat_norm_sq_pi [Fintype ι]
    (N : Size) (v : ℝ) (c₀ c₁ : ℂ) (h₀ : ‖c₀‖ < v) (h₁ : ‖c₁‖ < v)
    (σ : ι → ℝ) (κ : ι → ℂ) (p : MvPolynomial (Option ι) ℂ) :
    (∫ x : Option ι → ℂ, ‖MvPolynomial.eval x (coordinateHeat N (c₀ - c₁) p)‖ ^ 2
      ∂ellipticProductGaussian (fun i => i.elim (v / (N : ℕ)) σ)
        (fun i => i.elim (c₁ / (N : ℕ)) κ)) =
    ∫ x : Option ι → ℂ, ‖MvPolynomial.eval x p‖ ^ 2
      ∂ellipticProductGaussian (fun i => i.elim (v / (N : ℕ)) σ)
        (fun i => i.elim (c₀ / (N : ℕ)) κ) := by
  rw [integral_ellipticProductGaussian_option_norm_sq_eq_prod,
    integral_ellipticProductGaussian_option_norm_sq_eq_prod]
  exact integral_ellipticProductGaussian_coordinateHeat_norm_sq N v c₀ c₁ h₀ h₁ σ κ p

end HeatFlow
