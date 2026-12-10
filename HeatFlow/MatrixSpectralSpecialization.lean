module

public import HeatFlow.MatrixCoordinateHeatAlgebra
public import HeatFlow.GaussianProductHeatOperator

import Mathlib.Tactic.Ring

/-! Fixing the spectral variable intertwines the exact elliptic-coordinate generators. -/

@[expose] public section
noncomputable section
open MvPolynomial Finset
open HeatFlow.MatrixCoordinateHeatAlgebra

namespace HeatFlow

/-- Specialize the spectral variable while retaining every independent coordinate. -/
def specializeSpectral (N : Size) (z : ℂ) :
    MvPolynomial (CoordinateVariable N) ℂ →ₐ[ℂ] MvPolynomial (EllipticCoordinateIndex N) ℂ :=
  aeval (fun x : CoordinateVariable N => x.elim (C z) X)

theorem pderiv_specializeSpectral (N : Size) (z : ℂ) (q : EllipticCoordinateIndex N)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    pderiv q (specializeSpectral N z p) = specializeSpectral N z (pderiv (some q) p) := by
  have hf (x : CoordinateVariable N) :
      pderiv q (x.elim (C z) X : MvPolynomial (EllipticCoordinateIndex N) ℂ) =
        C (1 : ℂ) * aeval (fun x : CoordinateVariable N => x.elim (C z) X)
          (pderiv (some q) (X x : MvPolynomial (CoordinateVariable N) ℂ)) +
        C (0 : ℂ) * aeval (fun x : CoordinateVariable N => x.elim (C z) X)
          (pderiv (some q) (X x : MvPolynomial (CoordinateVariable N) ℂ)) := by
    cases x <;> simp [Pi.single_apply]
  simpa only [specializeSpectral, map_one, map_zero, one_mul, zero_mul, add_zero] using
    pderiv_aeval_two (fun x : CoordinateVariable N => x.elim (C z) X) q
      (some q) (some q) 1 0 hf p

/-- Specialization evaluates to the literal two-part spectral/coordinate evaluation. -/
theorem eval_specializeSpectral (N : Size) (z : ℂ) (y : EllipticCoordinateSpace N)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    eval y (specializeSpectral N z p) = aeval (fun x : CoordinateVariable N => x.elim z y) p := by
  change aeval y (aeval (fun x : CoordinateVariable N => x.elim (C z) X) p) = _
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun x : CoordinateVariable N => aeval y (x.elim (C z) X)) =
      (fun x : CoordinateVariable N => x.elim z y) := by
    funext x
    cases x <;> simp
  rw [he]

/-- The product generator is the sum of its coordinate actions. -/
theorem productCoordinateGenerator_apply_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (difference : ι → ℂ) (p : MvPolynomial ι ℂ) :
    productCoordinateGenerator difference (Finset.univ.toList) p =
      ∑ i : ι, (difference i / 2) • pderiv i (pderiv i p) := by
  rw [productCoordinateGenerator, Finset.sum_map_toList]
  simp [pow_two]

@[simp]
theorem specializeSpectral_C (N : Size) (z r : ℂ) :
    specializeSpectral N z (C r) = C r := by simp [specializeSpectral]

/-- The exact product-coordinate generator is the specialized signed Hessian,
including its full complex covariance parameter and normalization. -/
theorem productCoordinateGenerator_specializeSpectral (N : Size) (z c : ℂ)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    productCoordinateGenerator (ellipticCoordinatePseudo N c) Finset.univ.toList
        (specializeSpectral N z p) =
      (c / (2 * (N : ℕ)) : ℂ) • specializeSpectral N z (coordinateLaplacian N p) := by
  have hlap : coordinateLaplacian N p = ∑ i : Fin (N : ℕ), ∑ j : Fin (N : ℕ),
      coordinateSign N i j • pderiv (some (i,j)) (pderiv (some (i,j)) p) := by
    simpa only [MvPolynomial.smul_eq_C_mul] using coordinateLaplacian_apply N p
  rw [productCoordinateGenerator_apply_univ, Fintype.sum_prod_type, hlap]
  simp only [pderiv_specializeSpectral, map_sum, map_smul, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hn : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.pos.ne'
  unfold ellipticCoordinatePseudo coordinateSign
  split_ifs <;> field_simp

/-- Every repeated product generator has the exact normalized signed-Hessian action. -/
theorem productCoordinateGenerator_pow_specializeSpectral (N : Size) (z c : ℂ) (k : ℕ)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    (productCoordinateGenerator (ellipticCoordinatePseudo N c) Finset.univ.toList ^ k)
        (specializeSpectral N z p) =
      (c / (2 * (N : ℕ)) : ℂ) ^ k •
        specializeSpectral N z ((coordinateLaplacian N ^ k) p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp, ih, map_smul,
      productCoordinateGenerator_specializeSpectral, smul_smul]
    rw [mul_comm]

/-- Coordinate covariance differences are represented by the same signed parameter map. -/
theorem ellipticCoordinatePseudo_sub (N : Size) (c₀ c₁ : ℂ) (q : EllipticCoordinateIndex N) :
    ellipticCoordinatePseudo N c₀ q - ellipticCoordinatePseudo N c₁ q =
      ellipticCoordinatePseudo N (c₀ - c₁) q := by
  unfold ellipticCoordinatePseudo
  split_ifs <;> ring

/-- Arbitrary finite generator sums are the specialization of the exact coordinate heat sum. -/
theorem sum_productCoordinateGenerator_specializeSpectral (N : Size) (z c : ℂ) (cutoff : ℕ)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    (∑ k ∈ Finset.range cutoff, ((k.factorial : ℂ)⁻¹) •
      (productCoordinateGenerator (ellipticCoordinatePseudo N c) Finset.univ.toList ^ k)
        (specializeSpectral N z p)) =
      specializeSpectral N z (coordinateHeatSum N cutoff (c / (2 * (N : ℕ))) p) := by
  simp only [coordinateHeatSum, map_sum, map_smul,
    productCoordinateGenerator_pow_specializeSpectral, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp only [div_eq_mul_inv]
  ring

end HeatFlow
