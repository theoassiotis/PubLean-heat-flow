module

public import HeatFlow.SchurDifferential
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
The arbitrary-frame finite Schur differential. Its angular factor is kept
explicit; no global angular chart or change-of-variables formula is asserted.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix

namespace HeatFlow

/-- Infinitesimal Schur map for an arbitrary real-linear angular derivative. -/
def schurAngularDifferential {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (L : (SchurLowerIndex n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    SchurCoordinates n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  ((schurCommutatorMap T).restrictScalars ℝ).comp
      (L.comp (LinearMap.fst ℝ _ _)) +
    (schurUpperOfCoordinates.restrictScalars ℝ).comp (LinearMap.snd ℝ _ _)

@[simp] theorem schurAngularDifferential_apply {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ)
    (L : (SchurLowerIndex n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (p : SchurCoordinates n) :
    schurAngularDifferential T L p =
      L p.1 * T - T * L p.1 + schurUpperOfCoordinates p.2 := rfl

/-- Angular lower-coordinate derivative, before the Vandermonde block. -/
def schurAngularLowerMap {n : ℕ}
    (L : (SchurLowerIndex n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    (SchurLowerIndex n → ℂ) →ₗ[ℝ] (SchurLowerIndex n → ℂ) :=
  (schurLowerCoordinates.restrictScalars ℝ).comp L

/-- The same arbitrary-frame differential in fixed lower/upper matrix coordinates. -/
def schurAngularCoordinateDifferential {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ)
    (L : (SchurLowerIndex n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    SchurCoordinates n →ₗ[ℝ] SchurCoordinates n :=
  (schurMatrixCoordinates.restrictScalars ℝ).toLinearMap.comp
    (schurAngularDifferential T L)

/-- The arbitrary angular derivative only changes the angular determinant factor. -/
theorem det_schurAngularCoordinateDifferential {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (L : (SchurLowerIndex n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    (schurAngularCoordinateDifferential T L).det =
      (schurAngularLowerMap L).det *
        ‖(Matrix.vandermonde (fun i => T i i)).det‖ ^ 2 := by
  let C := (schurUpperCoordinates.restrictScalars ℝ).comp
    (((schurCommutatorMap T).restrictScalars ℝ).comp L)
  have he : schurAngularCoordinateDifferential T L =
      schurCoordinateTriangularMap
        (((schurLowerBlockMap T).restrictScalars ℝ).comp (schurAngularLowerMap L)) C := by
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · change schurLowerCoordinates
          (L p.1 * T - T * L p.1 + schurUpperOfCoordinates p.2) = _
      rw [map_add, schurLowerCoordinates_upper, add_zero,
        schurLowerCoordinates_commutator_eq_blockMap T _ hT]
      rfl
    · change schurUpperCoordinates
          (L p.1 * T - T * L p.1 + schurUpperOfCoordinates p.2) = _
      rw [map_add, schurUpperCoordinates_upper]
      rfl
  rw [he, det_schurCoordinateTriangularMap, LinearMap.det_comp,
    det_schurLowerBlockMap_restrictScalars_eq_vandermonde T hT, mul_comm]

/-- Absolute determinant version, with the angular chart factor visible. -/
theorem abs_det_schurAngularCoordinateDifferential {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (L : (SchurLowerIndex n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    |(schurAngularCoordinateDifferential T L).det| =
      |(schurAngularLowerMap L).det| *
        ‖(Matrix.vandermonde (fun i => T i i)).det‖ ^ 2 := by
  rw [det_schurAngularCoordinateDifferential T hT L, abs_mul,
    abs_of_nonneg (sq_nonneg ‖(Matrix.vandermonde (fun i => T i i)).det‖)]

/-- Right multiplication acts independently on the rows. -/
theorem det_matrixMulRight {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    (mulRightLinearMap (Fin n) ℂ U).det = U.det ^ n := by
  have hrow : mulRightLinearMap (Fin n) ℂ U =
      LinearMap.pi (fun i : Fin n => U.vecMulLinear.comp (LinearMap.proj i)) := by
    apply LinearMap.ext
    intro A
    rfl
  have hd : U.vecMulLinear.det = U.det := by
    rw [← Matrix.mulVecLin_transpose]
    change (Matrix.toLin' U.transpose).det = U.det
    rw [LinearMap.det_toLin', Matrix.det_transpose]
  rw [hrow]
  calc
    _ = ∏ i : Fin n, U.vecMulLinear.det :=
      LinearMap.det_pi (fun _ : Fin n => U.vecMulLinear)
    _ = _ := by simp [hd]

/-- Left multiplication has the same determinant, by transposing the row model. -/
theorem det_matrixMulLeft {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    (mulLeftLinearMap (Fin n) ℂ U).det = U.det ^ n := by
  let e := Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ
  have he : mulLeftLinearMap (Fin n) ℂ U =
      e.toLinearMap ∘ₗ (mulRightLinearMap (Fin n) ℂ U.transpose) ∘ₗ
        e.symm.toLinearMap := by
    apply LinearMap.ext
    intro A
    change U * A = (A.transpose * U.transpose).transpose
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [he, LinearMap.det_conj, det_matrixMulRight, Matrix.det_transpose]

/-- Two-sided matrix multiplication, viewed as a complex linear endomorphism. -/
def schurMatrixTwoSidedMap {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (mulRightLinearMap (Fin n) ℂ V).comp
    (mulLeftLinearMap (Fin n) ℂ U)

@[simp] theorem schurMatrixTwoSidedMap_apply {n : ℕ}
    (U V A : Matrix (Fin n) (Fin n) ℂ) :
    schurMatrixTwoSidedMap U V A = U * A * V := rfl

theorem det_schurMatrixTwoSidedMap {n : ℕ}
    (U V : Matrix (Fin n) (Fin n) ℂ) :
    (schurMatrixTwoSidedMap U V).det = (U.det * V.det) ^ n := by
  rw [schurMatrixTwoSidedMap, LinearMap.det_comp, det_matrixMulRight,
    det_matrixMulLeft, ← mul_pow, mul_comm V.det U.det]

/-- Conjugation by inverse matrices has determinant one even before taking modulus. -/
theorem det_schurMatrixTwoSidedMap_of_mul_eq_one {n : ℕ}
    (U V : Matrix (Fin n) (Fin n) ℂ) (hUV : U * V = 1) :
    (schurMatrixTwoSidedMap U V).det = 1 := by
  rw [det_schurMatrixTwoSidedMap, ← Matrix.det_mul, hUV, Matrix.det_one, one_pow]

/-- The real determinant of complex matrix conjugation is one. -/
theorem det_schurMatrixTwoSidedMap_restrictScalars_of_mul_eq_one {n : ℕ}
    (U V : Matrix (Fin n) (Fin n) ℂ) (hUV : U * V = 1) :
    ((schurMatrixTwoSidedMap U V).restrictScalars ℝ).det = 1 := by
  rw [LinearMap.det_restrictScalars,
    det_schurMatrixTwoSidedMap_of_mul_eq_one U V hUV, map_one]

/-- In particular, a unitary outer frame contributes no absolute real Jacobian factor. -/
theorem abs_det_schurUnitaryConjugation {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U * Uᴴ = 1) :
    |((schurMatrixTwoSidedMap U Uᴴ).restrictScalars ℝ).det| = 1 := by
  rw [det_schurMatrixTwoSidedMap_restrictScalars_of_mul_eq_one U Uᴴ hU, abs_one]

end HeatFlow
