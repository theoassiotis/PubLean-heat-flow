module

public import HeatFlow.GaussianProductHeatOperator

@[expose] public section
noncomputable section

open MeasureTheory MvPolynomial

namespace HeatFlow

variable {ι η : Type*}

/-- Exact relabeling formula for a polynomial expectation under the actual product Gaussian law. -/
theorem integral_ellipticProductGaussian_rename_polynomial [Fintype ι] [Fintype η]
    (e : ι ≃ η) (σ : η → ℝ) (κ : η → ℂ) (p : MvPolynomial ι ℂ) :
    (∫ x : η → ℂ, eval x (rename e p) ∂ellipticProductGaussian σ κ) =
    ∫ x : ι → ℂ, eval x p ∂ellipticProductGaussian (σ ∘ e) (κ ∘ e) := by
  have hi := (measurePreserving_piCongrLeft
    (fun i => ellipticScalarGaussian (σ i) (κ i)) e).integral_comp'
    (fun x : η → ℂ => eval x (rename e p))
  change (∫ x : ι → ℂ, eval ((MeasurableEquiv.piCongrLeft (fun _ : η => ℂ) e) x)
      (rename e p) ∂ellipticProductGaussian (σ ∘ e) (κ ∘ e)) =
    (∫ x : η → ℂ, eval x (rename e p) ∂ellipticProductGaussian σ κ) at hi
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [eval_rename]
  have he : ((MeasurableEquiv.piCongrLeft (fun _ : η => ℂ) e) x) ∘ e = x := by
    funext i
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : η => ℂ) e x i
  rw [he]

/-- The Option-indexed product Gaussian expectation is exactly the scalar/remaining product expectation. -/
theorem integral_ellipticProductGaussian_option_polynomial_eq_prod [Fintype ι]
    (σ₀ : ℝ) (κ₀ : ℂ) (σ : ι → ℝ) (κ : ι → ℂ) (p : MvPolynomial (Option ι) ℂ) :
    (∫ x : Option ι → ℂ, eval x p
      ∂ellipticProductGaussian (fun i => i.elim σ₀ σ) (fun i => i.elim κ₀ κ)) =
    ∫ x : ℂ × (ι → ℂ), eval (fun i => i.elim x.1 x.2) p
      ∂(ellipticScalarGaussian σ₀ κ₀).prod (ellipticProductGaussian σ κ) := by
  let μ : Option ι → Measure ℂ :=
    fun i => ellipticScalarGaussian (i.elim σ₀ σ) (i.elim κ₀ κ)
  change (∫ x : Option ι → ℂ, eval x p ∂Measure.pi μ) = _
  rw [← Measure.pi_map_piOptionEquivProd μ, integral_map_equiv]
  have hs (x : (ι → ℂ) × ℂ) :
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℂ)).symm x =
        (fun i => i.elim x.2 x.1) := by
    funext i
    cases i <;> rfl
  simp only [hs]
  let f (x : ℂ × (ι → ℂ)) : ℂ := eval (fun i => i.elim x.1 x.2) p
  exact integral_prod_swap (μ := ellipticScalarGaussian σ₀ κ₀)
    (ν := ellipticProductGaussian σ κ) f

/-- Freezing the other coordinates commutes with distinguished partial differentiation. -/
theorem coordinatePolynomial_pderiv_none (p : MvPolynomial (Option ι) ℂ) (y : ι → ℂ) :
    coordinatePolynomial (pderiv none p) y = (coordinatePolynomial p y).derivative := by
  simp only [coordinatePolynomial, optionEquivLeft_pderiv_none, Polynomial.derivative_map]

/-- Finite-product holomorphic Stein identity in the distinguished Option coordinate. -/
theorem integral_ellipticProductGaussian_option_stein [Fintype ι]
    (σ₀ : ℝ) (κ₀ : ℂ) (h : ‖κ₀‖ ≤ σ₀) (σ : ι → ℝ) (κ : ι → ℂ)
    (p : MvPolynomial (Option ι) ℂ) :
    (∫ x : Option ι → ℂ, x none * eval x p
      ∂ellipticProductGaussian (fun i => i.elim σ₀ σ) (fun i => i.elim κ₀ κ)) =
      κ₀ * ∫ x : Option ι → ℂ, eval x (pderiv none p)
        ∂ellipticProductGaussian (fun i => i.elim σ₀ σ) (fun i => i.elim κ₀ κ) := by
  have heval (x : Option ι → ℂ) : x none * eval x p = eval x (X none * p) := by simp
  simp_rw [heval]
  rw [integral_ellipticProductGaussian_option_polynomial_eq_prod,
    integral_ellipticProductGaussian_option_polynomial_eq_prod]
  have hL := (allFiniteLp_ellipticProductGaussian_option σ₀ κ₀ σ κ (X none * p)
    1 (by norm_num)).integrable (by norm_num)
  have hR := (allFiniteLp_ellipticProductGaussian_option σ₀ κ₀ σ κ (pderiv none p)
    1 (by norm_num)).integrable (by norm_num)
  rw [integral_prod_symm _ hL, integral_prod_symm _ hR, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [map_mul, eval_X, Option.elim_none, eval_eq_coordinatePolynomial_eval,
    coordinatePolynomial_pderiv_none]
  simpa using ellipticScalarGaussian_polynomial_stein_closed σ₀ κ₀ h
    (coordinatePolynomial p y) (1 : Polynomial ℂ)

/-- Holomorphic Stein identity for every coordinate of the actual finite product
elliptic Gaussian law, including singular covariance and zero variance. -/
theorem integral_ellipticProductGaussian_polynomial_stein [Fintype ι] [DecidableEq ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (i : ι) (h : ‖κ i‖ ≤ σ i) (p : MvPolynomial ι ℂ) :
    (∫ x : ι → ℂ, x i * eval x p ∂ellipticProductGaussian σ κ) =
      κ i * ∫ x : ι → ℂ, eval x (pderiv i p) ∂ellipticProductGaussian σ κ := by
  let e := Equiv.optionSubtypeNe i
  let q := rename e.symm p
  have hσ : σ ∘ e = fun j => j.elim (σ i) (fun k : {j // j ≠ i} => σ k) := by
    funext j
    cases j <;> rfl
  have hκ : κ ∘ e = fun j => j.elim (κ i) (fun k : {j // j ≠ i} => κ k) := by
    funext j
    cases j <;> rfl
  have hr : rename e q = p := by simp [q, rename_rename]
  have hd : rename e (pderiv none q) = pderiv i p := by
    rw [← pderiv_rename e.injective]
    simp only [e, Equiv.optionSubtypeNe_none, hr]
  have ho := integral_ellipticProductGaussian_option_stein (σ i) (κ i) h
    (fun k : {j // j ≠ i} => σ k) (fun k : {j // j ≠ i} => κ k) q
  have ho' : (∫ x : Option {j // j ≠ i} → ℂ, eval x (X none * q)
      ∂ellipticProductGaussian (σ ∘ e) (κ ∘ e)) =
      κ i * ∫ x : Option {j // j ≠ i} → ℂ, eval x (pderiv none q)
        ∂ellipticProductGaussian (σ ∘ e) (κ ∘ e) := by
    simpa only [hσ, hκ, map_mul, eval_X] using ho
  rw [← integral_ellipticProductGaussian_rename_polynomial e σ κ,
    ← integral_ellipticProductGaussian_rename_polynomial e σ κ, map_mul, rename_X, hr, hd] at ho'
  simpa only [e, Equiv.optionSubtypeNe_none, map_mul, eval_X] using ho'

/-- The exact unconjugated second moments of the actual independent coordinates. -/
theorem integral_ellipticProductGaussian_coordinate_mul [Fintype ι] [DecidableEq ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (i j : ι) (h : ‖κ i‖ ≤ σ i) :
    (∫ x : ι → ℂ, x i * x j ∂ellipticProductGaussian σ κ) =
      if i = j then κ i else 0 := by
  have hs := integral_ellipticProductGaussian_polynomial_stein σ κ i h (X j)
  simpa [Pi.single_apply, eq_comm] using hs

/-- The exact fourth moment of each independent complex Gaussian coordinate. -/
theorem integral_ellipticProductGaussian_coordinate_fourth [Fintype ι] [DecidableEq ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (i : ι) (h : ‖κ i‖ ≤ σ i) :
    (∫ x : ι → ℂ, x i ^ 4 ∂ellipticProductGaussian σ κ) = 3 * κ i ^ 2 := by
  have h₂ : (∫ x : ι → ℂ, x i ^ 2 ∂ellipticProductGaussian σ κ) = κ i := by
    simpa only [pow_two, ite_true] using integral_ellipticProductGaussian_coordinate_mul σ κ i i h
  have hs := integral_ellipticProductGaussian_polynomial_stein σ κ i h (X i ^ 3)
  simp only [map_pow, eval_X, pderiv_pow, pderiv_X_self, map_mul, map_natCast,
    mul_one, Nat.reduceSub] at hs
  have he (x : ι → ℂ) : x i * x i ^ 3 = x i ^ 4 := by ring
  simp_rw [he] at hs
  rw [integral_const_mul, h₂] at hs
  exact hs.trans (by ring)

/-- Fourth Wick pairing for the actual independent complex Gaussian coordinates. -/
theorem integral_ellipticProductGaussian_coordinate_fourfold [Fintype ι] [DecidableEq ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (h : ∀ i, ‖κ i‖ ≤ σ i) (i j k l : ι) :
    (∫ x : ι → ℂ, x i * (x j * x k * x l) ∂ellipticProductGaussian σ κ) =
      κ i * ((if i = j then κ k * (if k = l then 1 else 0) else 0) +
        (if i = k then κ j * (if j = l then 1 else 0) else 0) +
        (if i = l then κ j * (if j = k then 1 else 0) else 0)) := by
  have hc (a : ι) := allFiniteLp_ellipticProductGaussian_coordinate σ κ a
  have hp (a b : ι) : Integrable (fun x : ι → ℂ => x a * x b) (ellipticProductGaussian σ κ) :=
    ((hc a).mul (hc b) 1 (by norm_num)).integrable (by norm_num)
  have hs := integral_ellipticProductGaussian_polynomial_stein σ κ i (h i) (X j * X k * X l)
  have he (x : ι → ℂ) : eval x (pderiv i (X j * X k * X l : MvPolynomial ι ℂ)) =
      (if i = j then 1 else 0) * (x k * x l) +
      (if i = k then 1 else 0) * (x j * x l) +
      (if i = l then 1 else 0) * (x j * x k) := by
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, eval_X,
      apply_ite, map_zero, map_one]
    grind
  simp only [map_mul, eval_X, he] at hs
  rw [integral_add
      (f := fun x : ι → ℂ => (if i = j then 1 else 0) * (x k * x l) +
        (if i = k then 1 else 0) * (x j * x l))
      (g := fun x : ι → ℂ => (if i = l then 1 else 0) * (x j * x k))
      (((hp k l).const_mul _).add ((hp j l).const_mul _)) ((hp j k).const_mul _),
    integral_add
      (f := fun x : ι → ℂ => (if i = j then 1 else 0) * (x k * x l))
      (g := fun x : ι → ℂ => (if i = k then 1 else 0) * (x j * x l))
      ((hp k l).const_mul _) ((hp j l).const_mul _)] at hs
  simp only [integral_const_mul, integral_ellipticProductGaussian_coordinate_mul σ κ k l (h k),
    integral_ellipticProductGaussian_coordinate_mul σ κ j l (h j),
    integral_ellipticProductGaussian_coordinate_mul σ κ j k (h j)] at hs
  convert hs using 1; split_ifs <;> ring

end HeatFlow
