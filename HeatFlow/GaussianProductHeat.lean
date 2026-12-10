module

public import HeatFlow.GaussianCoordinateHeat
public import HeatFlow.GaussianEllipticBoundary
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section

open MeasureTheory

namespace HeatFlow

variable {ι η : Type*}

/-- Coordinate relabeling preserves the actual product Gaussian polynomial norm. -/
theorem integral_ellipticProductGaussian_rename [Fintype ι] [Fintype η]
    (e : ι ≃ η) (σ : η → ℝ) (κ : η → ℂ) (p : MvPolynomial ι ℂ) :
    (∫ x : η → ℂ, ‖MvPolynomial.eval x (MvPolynomial.rename e p)‖ ^ 2
      ∂ellipticProductGaussian σ κ) =
    ∫ x : ι → ℂ, ‖MvPolynomial.eval x p‖ ^ 2
      ∂ellipticProductGaussian (σ ∘ e) (κ ∘ e) := by
  have hi := (measurePreserving_piCongrLeft
    (fun i => ellipticScalarGaussian (σ i) (κ i)) e).integral_comp'
    (fun x : η → ℂ => ‖MvPolynomial.eval x (MvPolynomial.rename e p)‖ ^ 2)
  change (∫ x : ι → ℂ,
      ‖MvPolynomial.eval ((MeasurableEquiv.piCongrLeft (fun _ : η => ℂ) e) x)
        (MvPolynomial.rename e p)‖ ^ 2 ∂ellipticProductGaussian (σ ∘ e) (κ ∘ e)) =
      (∫ x : η → ℂ, ‖MvPolynomial.eval x (MvPolynomial.rename e p)‖ ^ 2
        ∂ellipticProductGaussian σ κ) at hi
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [MvPolynomial.eval_rename]
  have he : ((MeasurableEquiv.piCongrLeft (fun _ : η => ℂ) e) x) ∘ e = x := by
    funext i
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : η => ℂ) e x i
  rw [he]

/-- Closed-admissibility one-coordinate norm transfer for actual product laws. -/
theorem integral_ellipticProductGaussian_coordinateHeat_norm_sq_closed [Fintype ι]
    (v : ℝ) (c₀ c₁ : ℂ) (h₀ : ‖c₀‖ ≤ v) (h₁ : ‖c₁‖ ≤ v)
    (σ : ι → ℝ) (κ : ι → ℂ) (p : MvPolynomial (Option ι) ℂ) :
    (∫ x : Option ι → ℂ, ‖MvPolynomial.eval x (coordinateHeat 1 (c₀ - c₁) p)‖ ^ 2
      ∂ellipticProductGaussian (fun i => i.elim v σ) (fun i => i.elim c₁ κ)) =
    ∫ x : Option ι → ℂ, ‖MvPolynomial.eval x p‖ ^ 2
      ∂ellipticProductGaussian (fun i => i.elim v σ) (fun i => i.elim c₀ κ) := by
  rw [integral_ellipticProductGaussian_option_norm_sq_eq_prod,
    integral_ellipticProductGaussian_option_norm_sq_eq_prod]
  rw [integral_prod_symm _ (integrable_ellipticProductGaussian_option_norm_sq
      v c₁ σ κ (coordinateHeat 1 (c₀ - c₁) p)),
    integral_prod_symm _ (integrable_ellipticProductGaussian_option_norm_sq
      v c₀ σ κ p)]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [eval_eq_coordinatePolynomial_eval, coordinatePolynomial_coordinateHeat]
  simpa using integral_ellipticScalarGaussian_heat_norm_sq_closed 1 v c₀ c₁ h₀ h₁
    (coordinatePolynomial p y)

/-- Apply scalar heat in one coordinate of an arbitrary variable type. -/
def coordinateHeatAt [DecidableEq ι] (i : ι) (t : ℂ) (p : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  MvPolynomial.rename (Equiv.optionSubtypeNe i)
    (coordinateHeat 1 t (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm p))

/-- A single-coordinate covariance change is an actual product Gaussian isometry. -/
theorem integral_ellipticProductGaussian_coordinateHeatAt_norm_sq [Fintype ι] [DecidableEq ι]
    (i : ι) (σ : ι → ℝ) (κ : ι → ℂ) (c : ℂ)
    (h₀ : ‖κ i‖ ≤ σ i) (h₁ : ‖c‖ ≤ σ i) (p : MvPolynomial ι ℂ) :
    (∫ x : ι → ℂ, ‖MvPolynomial.eval x (coordinateHeatAt i (κ i - c) p)‖ ^ 2
      ∂ellipticProductGaussian σ (Function.update κ i c)) =
    ∫ x : ι → ℂ, ‖MvPolynomial.eval x p‖ ^ 2 ∂ellipticProductGaussian σ κ := by
  classical
  let e := Equiv.optionSubtypeNe i
  let q := MvPolynomial.rename e.symm p
  have hσ : σ ∘ e = fun j => j.elim (σ i) (fun k : {j // j ≠ i} => σ k) := by
    funext j
    cases j <;> rfl
  have hκ : κ ∘ e = fun j => j.elim (κ i) (fun k : {j // j ≠ i} => κ k) := by
    funext j
    cases j <;> rfl
  have hu : Function.update κ i c ∘ e =
      fun j => j.elim c (fun k : {j // j ≠ i} => κ k) := by
    funext j
    cases j with
    | none => simp [e]
    | some j => simp [e, j.property]
  have hr : MvPolynomial.rename e q = p := by
    simp [q, MvPolynomial.rename_rename]
  change (∫ x : ι → ℂ, ‖MvPolynomial.eval x (MvPolynomial.rename e (coordinateHeat 1 (κ i - c) q))‖ ^ 2
    ∂ellipticProductGaussian σ (Function.update κ i c)) = _
  rw [integral_ellipticProductGaussian_rename e, hσ, hu,
    integral_ellipticProductGaussian_coordinateHeat_norm_sq_closed (σ i) (κ i) c h₀ h₁]
  rw [← hσ, ← hκ, ← integral_ellipticProductGaussian_rename e σ κ q, hr]

/-- Change only the covariances in a finite coordinate list. -/
def partialCoordinateCovariance [DecidableEq ι] (coordinates : List ι)
    (κ₀ κ₁ : ι → ℂ) (i : ι) : ℂ := if i ∈ coordinates then κ₁ i else κ₀ i

/-- Sequential finite coordinate heat; each listed coordinate is transformed once. -/
def productCoordinateHeat [DecidableEq ι] (difference : ι → ℂ) :
    List ι → MvPolynomial ι ℂ → MvPolynomial ι ℂ
  | [], p => p
  | i :: is, p => coordinateHeatAt i (difference i) (productCoordinateHeat difference is p)

/-- Simultaneous covariance transfer for any finite list of distinct coordinates,
with all integrability and independence supplied by the actual product Gaussian law. -/
theorem integral_ellipticProductGaussian_productCoordinateHeat_list_norm_sq
    [Fintype ι] [DecidableEq ι] (coordinates : List ι) (hn : coordinates.Nodup)
    (σ : ι → ℝ) (κ₀ κ₁ : ι → ℂ)
    (h₀ : ∀ i, ‖κ₀ i‖ ≤ σ i) (h₁ : ∀ i, ‖κ₁ i‖ ≤ σ i) (p : MvPolynomial ι ℂ) :
    (∫ x : ι → ℂ,
      ‖MvPolynomial.eval x (productCoordinateHeat (fun i => κ₀ i - κ₁ i) coordinates p)‖ ^ 2
      ∂ellipticProductGaussian σ (partialCoordinateCovariance coordinates κ₀ κ₁)) =
    ∫ x : ι → ℂ, ‖MvPolynomial.eval x p‖ ^ 2 ∂ellipticProductGaussian σ κ₀ := by
  induction coordinates with
  | nil =>
    have he : partialCoordinateCovariance ([] : List ι) κ₀ κ₁ = κ₀ := by
      funext i
      simp [partialCoordinateCovariance]
    rw [productCoordinateHeat, he]
  | cons i is ih =>
    obtain ⟨hi, his⟩ := List.nodup_cons.mp hn
    let κ := partialCoordinateCovariance is κ₀ κ₁
    have hκ : κ i = κ₀ i := by simp [κ, partialCoordinateCovariance, hi]
    have hu : Function.update κ i (κ₁ i) = partialCoordinateCovariance (i :: is) κ₀ κ₁ := by
      funext j
      by_cases he : j = i
      · subst j
        simp [partialCoordinateCovariance]
      · simp [partialCoordinateCovariance, κ, he]
    change (∫ x : ι → ℂ,
      ‖MvPolynomial.eval x (coordinateHeatAt i (κ₀ i - κ₁ i)
        (productCoordinateHeat (fun j => κ₀ j - κ₁ j) is p))‖ ^ 2
      ∂ellipticProductGaussian σ (partialCoordinateCovariance (i :: is) κ₀ κ₁)) = _
    rw [← hu, ← hκ,
      integral_ellipticProductGaussian_coordinateHeatAt_norm_sq i σ κ (κ₁ i)
        (by rw [hκ]; exact h₀ i) (h₁ i)]
    exact ih his

/-- The finite-coordinate heat transformation over every coordinate of a finite type. -/
def ellipticProductHeat [Fintype ι] [DecidableEq ι]
    (κ₀ κ₁ : ι → ℂ) (p : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  productCoordinateHeat (fun i => κ₀ i - κ₁ i) Finset.univ.toList p

/-- Actual multivariate polynomial covariance norm transfer on the closed admissible domain. -/
theorem integral_ellipticProductGaussian_heat_norm_sq [Fintype ι] [DecidableEq ι]
    (σ : ι → ℝ) (κ₀ κ₁ : ι → ℂ)
    (h₀ : ∀ i, ‖κ₀ i‖ ≤ σ i) (h₁ : ∀ i, ‖κ₁ i‖ ≤ σ i) (p : MvPolynomial ι ℂ) :
    (∫ x : ι → ℂ, ‖MvPolynomial.eval x (ellipticProductHeat κ₀ κ₁ p)‖ ^ 2
      ∂ellipticProductGaussian σ κ₁) =
    ∫ x : ι → ℂ, ‖MvPolynomial.eval x p‖ ^ 2 ∂ellipticProductGaussian σ κ₀ := by
  have he : partialCoordinateCovariance (Finset.univ.toList : List ι) κ₀ κ₁ = κ₁ := by
    funext i
    simp [partialCoordinateCovariance]
  simpa only [ellipticProductHeat, he] using
    integral_ellipticProductGaussian_productCoordinateHeat_list_norm_sq
      (Finset.univ.toList : List ι) (Finset.nodup_toList _) σ κ₀ κ₁ h₀ h₁ p

end HeatFlow
