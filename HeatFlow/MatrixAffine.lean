module

public import HeatFlow.HeatAffine
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial

namespace HeatFlow

/-- Affine characteristic-polynomial normalization, including zero scale. -/
theorem charpoly_comp_affine (N : Size) (A : Mat N) (u b : ℂ) :
    (Matrix.scalar (Fin (N : ℕ)) b + u • A).charpoly.comp (C u * X + C b) =
      C (u ^ (N : ℕ)) * A.charpoly := by
  apply Polynomial.funext
  intro z
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin (N : ℕ)) (u * z + b) -
      (Matrix.scalar (Fin (N : ℕ)) b + u • A) =
      u • (Matrix.scalar (Fin (N : ℕ)) z - A) := by
    ext i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-- The heat-scaled matrix identity underlying the affine change in Eq. (51). -/
theorem heat_charpoly_comp_affine (N : Size) (A : Mat N) (t u b : ℂ) (hu : u ≠ 0) :
    (heat N t (Matrix.scalar (Fin (N : ℕ)) b + u • A).charpoly).comp
        (C u * X + C b) =
      C (u ^ (N : ℕ)) * heat N (t / u ^ 2) A.charpoly := by
  rw [heat_comp_affine_inv N t _ u b hu, charpoly_comp_affine, heat_C_mul]

/-- Covariance parameters both divide by the complex square under affine normalization. -/
theorem covarianceHeat_charpoly_comp_affine (N : Size) (A : Mat N)
    (c₀ c₁ u b : ℂ) (hu : u ≠ 0) :
    (covarianceHeat N c₀ c₁ (Matrix.scalar (Fin (N : ℕ)) b + u • A).charpoly).comp
        (C u * X + C b) =
      C (u ^ (N : ℕ)) * covarianceHeat N (c₀ / u ^ 2) (c₁ / u ^ 2) A.charpoly := by
  simpa only [covarianceHeat, sub_div] using
    heat_charpoly_comp_affine N A (c₀ - c₁) u b hu

/-- The deterministic matrix rearrangement used to normalize the boundary source. -/
theorem affine_matrix_normalization (N : Size) (A Z : Mat N) (u b : ℂ) (hu : u ≠ 0) :
    Matrix.scalar (Fin (N : ℕ)) b + u • (A + u⁻¹ • Z) =
      Matrix.scalar (Fin (N : ℕ)) b + u • A + Z := by
  rw [smul_add, smul_smul, mul_inv_cancel₀ hu, one_smul, add_assoc]

/-- The source-facing affine characteristic-polynomial heat identity of Eq. (51). -/
theorem covarianceHeat_charpoly_affine_source (N : Size) (A Z : Mat N)
    (c₀ c₁ u b : ℂ) (hu : u ≠ 0) :
    (covarianceHeat N c₀ c₁
      (Matrix.scalar (Fin (N : ℕ)) b + u • A + Z).charpoly).comp
        (C u * X + C b) =
      C (u ^ (N : ℕ)) * covarianceHeat N (c₀ / u ^ 2) (c₁ / u ^ 2)
        (A + u⁻¹ • Z).charpoly := by
  rw [← affine_matrix_normalization N A Z u b hu]
  exact covarianceHeat_charpoly_comp_affine N (A + u⁻¹ • Z) c₀ c₁ u b hu

end HeatFlow
