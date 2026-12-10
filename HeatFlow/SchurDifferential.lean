module

public import HeatFlow.SchurJacobianBlock
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
Finite real differential algebra for Schur coordinates. This identifies the
lower/upper coordinate derivative and its determinant; it does not assert a
global Schur chart, inverse function theorem, or measure change of variables.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate Matrix

namespace HeatFlow

/-- Coordinates on the upper triangular entries, including the diagonal. -/
def SchurUpperIndex (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

deriving instance Fintype, DecidableEq for SchurUpperIndex

namespace SchurUpperIndex

def row {n : ℕ} (p : SchurUpperIndex n) : Fin n := p.val.1
def col {n : ℕ} (p : SchurUpperIndex n) : Fin n := p.val.2

theorem row_le_col {n : ℕ} (p : SchurUpperIndex n) : p.row ≤ p.col := p.property

def mk {n : ℕ} (i j : Fin n) (h : i ≤ j) : SchurUpperIndex n := ⟨(i,j), h⟩

@[simp] theorem row_mk {n : ℕ} (i j : Fin n) (h : i ≤ j) : (mk i j h).row = i := rfl
@[simp] theorem col_mk {n : ℕ} (i j : Fin n) (h : i ≤ j) : (mk i j h).col = j := rfl

@[ext] theorem ext {n : ℕ} {p q : SchurUpperIndex n}
    (hr : p.row = q.row) (hc : p.col = q.col) : p = q :=
  Subtype.ext (Prod.ext hr hc)

end SchurUpperIndex

abbrev SchurCoordinates (n : ℕ) :=
  (SchurLowerIndex n → ℂ) × (SchurUpperIndex n → ℂ)

/-- Extract the upper triangular entries. -/
def schurUpperCoordinates {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (SchurUpperIndex n → ℂ) where
  toFun A p := A p.row p.col
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Insert the upper entries, with zero below the diagonal. -/
def schurUpperOfCoordinates {n : ℕ} :
    (SchurUpperIndex n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun v i j := if h : i ≤ j then v (SchurUpperIndex.mk i j h) else 0
  map_add' v w := by
    ext i j
    change (if h : i ≤ j then (v + w) (SchurUpperIndex.mk i j h) else 0) =
      (if h : i ≤ j then v (SchurUpperIndex.mk i j h) else 0) +
      (if h : i ≤ j then w (SchurUpperIndex.mk i j h) else 0)
    split_ifs <;> simp
  map_smul' c v := by
    ext i j
    change (if h : i ≤ j then (c • v) (SchurUpperIndex.mk i j h) else 0) =
      c • (if h : i ≤ j then v (SchurUpperIndex.mk i j h) else 0)
    split_ifs <;> simp

@[simp] theorem schurUpperCoordinates_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (p : SchurUpperIndex n) :
    schurUpperCoordinates A p = A p.row p.col := rfl

@[simp] theorem schurUpperOfCoordinates_apply {n : ℕ}
    (v : SchurUpperIndex n → ℂ) (i j : Fin n) :
    schurUpperOfCoordinates v i j =
      if h : i ≤ j then v (SchurUpperIndex.mk i j h) else 0 := rfl

@[simp] theorem schurUpperCoordinates_upper {n : ℕ}
    (v : SchurUpperIndex n → ℂ) :
    schurUpperCoordinates (schurUpperOfCoordinates v) = v := by
  funext p
  rw [schurUpperCoordinates_apply, schurUpperOfCoordinates_apply,
    dite_eq_left p.row_le_col]
  rfl

@[simp] theorem schurLowerCoordinates_upper {n : ℕ}
    (v : SchurUpperIndex n → ℂ) :
    schurLowerCoordinates (schurUpperOfCoordinates v) = 0 := by
  funext p
  simp [schurUpperOfCoordinates_apply, not_le_of_gt p.col_lt_row]

@[simp] theorem schurUpperCoordinates_lower {n : ℕ}
    (v : SchurLowerIndex n → ℂ) :
    schurUpperCoordinates (schurLowerEmbedding v) = 0 := by
  funext p
  simp [schurLowerEmbedding_apply, not_lt_of_ge p.row_le_col]

/-- The exact complex linear decomposition into strict lower and upper entries. -/
def schurMatrixCoordinates {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] SchurCoordinates n where
  toFun A := (schurLowerCoordinates A, schurUpperCoordinates A)
  invFun p := schurLowerEmbedding p.1 + schurUpperOfCoordinates p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by
    ext i j
    change schurLowerEmbedding (schurLowerCoordinates A) i j +
      schurUpperOfCoordinates (schurUpperCoordinates A) i j = A i j
    by_cases h : j < i
    · simp [schurLowerEmbedding_apply, schurUpperOfCoordinates_apply, h,
        not_le_of_gt h]
    · simp [schurLowerEmbedding_apply, schurUpperOfCoordinates_apply, h,
        le_of_not_gt h]
  right_inv p := by
    apply Prod.ext
    · change schurLowerCoordinates (schurLowerEmbedding p.1 +
        schurUpperOfCoordinates p.2) = p.1
      rw [map_add, schurLowerCoordinates_embedding, schurLowerCoordinates_upper, add_zero]
    · change schurUpperCoordinates (schurLowerEmbedding p.1 +
        schurUpperOfCoordinates p.2) = p.2
      rw [map_add, schurUpperCoordinates_lower, schurUpperCoordinates_upper, zero_add]

/-- The zero-diagonal skew-Hermitian matrix specified by its strict lower entries. -/
def schurSkewOfLower {n : ℕ} :
    (SchurLowerIndex n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun v := schurLowerEmbedding v - (schurLowerEmbedding v)ᴴ
  map_add' v w := by
    simp only [map_add, Matrix.conjTranspose_add]
    abel
  map_smul' c v := by
    change schurLowerEmbedding (c • v) - (schurLowerEmbedding (c • v))ᴴ =
      c • (schurLowerEmbedding v - (schurLowerEmbedding v)ᴴ)
    have hs : schurLowerEmbedding (c • v) = c • schurLowerEmbedding v :=
      (schurLowerEmbedding.restrictScalars ℝ).map_smul c v
    rw [hs, Matrix.conjTranspose_smul, star_trivial, smul_sub]

@[simp] theorem schurSkewOfLower_apply {n : ℕ} (v : SchurLowerIndex n → ℂ) :
    schurSkewOfLower v = schurLowerEmbedding v - (schurLowerEmbedding v)ᴴ := rfl

/-- Continuous real-linear upper insertion for the local Schur chart. -/
def schurUpperOfCoordinatesCLM {n : ℕ} :
    (SchurUpperIndex n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (schurUpperOfCoordinates.restrictScalars ℝ).toContinuousLinearMap

/-- Continuous real-linear skew insertion for the local Schur chart. -/
def schurSkewOfLowerCLM {n : ℕ} :
    (SchurLowerIndex n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  schurSkewOfLower.toContinuousLinearMap

@[simp] theorem schurSkewOfLowerCLM_apply {n : ℕ} (v : SchurLowerIndex n → ℂ) :
    schurSkewOfLowerCLM v = schurSkewOfLower v := rfl

@[simp] theorem schurUpperOfCoordinatesCLM_apply {n : ℕ}
    (v : SchurUpperIndex n → ℂ) :
    schurUpperOfCoordinatesCLM v = schurUpperOfCoordinates v := rfl

/-- The chosen infinitesimal unitary coordinate is skew-Hermitian. -/
theorem conjTranspose_schurSkewOfLower {n : ℕ} (v : SchurLowerIndex n → ℂ) :
    (schurSkewOfLower v)ᴴ = -schurSkewOfLower v := by
  rw [schurSkewOfLower_apply, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, neg_sub]

@[simp] theorem schurSkewOfLower_diagonal {n : ℕ}
    (v : SchurLowerIndex n → ℂ) (i : Fin n) : schurSkewOfLower v i i = 0 := by
  simp [schurSkewOfLower_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    schurLowerEmbedding_apply]

@[simp] theorem schurLowerCoordinates_conjTranspose_lower {n : ℕ}
    (v : SchurLowerIndex n → ℂ) :
    schurLowerCoordinates (schurLowerEmbedding v)ᴴ = 0 := by
  funext p
  simp [Matrix.conjTranspose_apply, schurLowerEmbedding_apply,
    not_lt_of_gt p.col_lt_row]

@[simp] theorem schurLowerCoordinates_skew {n : ℕ}
    (v : SchurLowerIndex n → ℂ) :
    schurLowerCoordinates (schurSkewOfLower v) = v := by
  rw [schurSkewOfLower_apply, map_sub, schurLowerCoordinates_embedding,
    schurLowerCoordinates_conjTranspose_lower, sub_zero]

theorem schurUpperOfCoordinates_isUpperTriangular {n : ℕ}
    (v : SchurUpperIndex n → ℂ) : (schurUpperOfCoordinates v).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp [schurUpperOfCoordinates_apply, not_le_of_gt hij]

/-- The matrix-valued infinitesimal Schur map `[skew(K),T]+upper(H)`. -/
def schurDifferential {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    SchurCoordinates n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  ((schurCommutatorMap T).restrictScalars ℝ).comp
      (schurSkewOfLower.comp (LinearMap.fst ℝ _ _)) +
    (schurUpperOfCoordinates.restrictScalars ℝ).comp (LinearMap.snd ℝ _ _)

@[simp] theorem schurDifferential_apply {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (p : SchurCoordinates n) :
    schurDifferential T p =
      schurSkewOfLower p.1 * T - T * schurSkewOfLower p.1 +
        schurUpperOfCoordinates p.2 := rfl

/-- Express the matrix-valued differential in the fixed lower/upper coordinates. -/
def schurCoordinateDifferential {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    SchurCoordinates n →ₗ[ℝ] SchurCoordinates n :=
  (schurMatrixCoordinates.restrictScalars ℝ).toLinearMap.comp (schurDifferential T)

/-- The upper-left coupling is harmless for the determinant. -/
def schurDifferentialUpperCoupling {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    (SchurLowerIndex n → ℂ) →ₗ[ℝ] (SchurUpperIndex n → ℂ) :=
  (schurUpperCoordinates.restrictScalars ℝ).comp
    (((schurCommutatorMap T).restrictScalars ℝ).comp schurSkewOfLower)

theorem schurCoordinateDifferential_apply {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (p : SchurCoordinates n) :
    schurCoordinateDifferential T p =
      (schurLowerBlockMap T p.1, schurDifferentialUpperCoupling T p.1 + p.2) := by
  apply Prod.ext
  · change schurLowerCoordinates
        (schurSkewOfLower p.1 * T - T * schurSkewOfLower p.1 +
          schurUpperOfCoordinates p.2) = _
    rw [map_add, schurLowerCoordinates_upper, add_zero,
      schurLowerCoordinates_commutator_eq_blockMap T _ hT, schurLowerCoordinates_skew]
  · change schurUpperCoordinates
        (schurSkewOfLower p.1 * T - T * schurSkewOfLower p.1 +
          schurUpperOfCoordinates p.2) = _
    rw [map_add, schurUpperCoordinates_upper]
    rfl

/-- A lower block triangular coordinate map with identity upper-coordinate block. -/
def schurCoordinateTriangularMap {n : ℕ}
    (f : (SchurLowerIndex n → ℂ) →ₗ[ℝ] (SchurLowerIndex n → ℂ))
    (C : (SchurLowerIndex n → ℂ) →ₗ[ℝ] (SchurUpperIndex n → ℂ)) :
    SchurCoordinates n →ₗ[ℝ] SchurCoordinates n :=
  (f.comp (LinearMap.fst ℝ _ _)).prod
    (C.comp (LinearMap.fst ℝ _ _) + LinearMap.snd ℝ _ _)

theorem det_schurCoordinateTriangularMap {n : ℕ}
    (f : (SchurLowerIndex n → ℂ) →ₗ[ℝ] (SchurLowerIndex n → ℂ))
    (C : (SchurLowerIndex n → ℂ) →ₗ[ℝ] (SchurUpperIndex n → ℂ)) :
    (schurCoordinateTriangularMap f C).det = f.det := by
  let b := Module.Free.chooseBasis ℝ (SchurLowerIndex n → ℂ)
  let b' := Module.Free.chooseBasis ℝ (SchurUpperIndex n → ℂ)
  have hm : LinearMap.toMatrix (b.prod b') (b.prod b')
      (schurCoordinateTriangularMap f C) =
      Matrix.fromBlocks (LinearMap.toMatrix b b f) 0
        (LinearMap.toMatrix b b' C) 1 := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix, schurCoordinateTriangularMap,
        Finsupp.single_apply, Matrix.one_apply, eq_comm]
  rw [← LinearMap.det_toMatrix (b.prod b'), hm,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, LinearMap.det_toMatrix]

/-- Full finite Schur differential determinant, in exact real coordinates. -/
theorem det_schurCoordinateDifferential {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular) :
    (schurCoordinateDifferential T).det =
      ‖(Matrix.vandermonde (fun i => T i i)).det‖ ^ 2 := by
  have he : schurCoordinateDifferential T =
      schurCoordinateTriangularMap ((schurLowerBlockMap T).restrictScalars ℝ)
        (schurDifferentialUpperCoupling T) := by
    apply LinearMap.ext
    intro p
    exact schurCoordinateDifferential_apply T hT p
  rw [he, det_schurCoordinateTriangularMap,
    det_schurLowerBlockMap_restrictScalars_eq_vandermonde T hT]

/-- Distinct diagonal entries make the finite coordinate differential orientation-positive. -/
theorem det_schurCoordinateDifferential_pos {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (hdiag : Function.Injective (fun i => T i i)) :
    0 < (schurCoordinateDifferential T).det := by
  rw [det_schurCoordinateDifferential T hT]
  exact sq_pos_of_pos (norm_pos_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hdiag))

/-- The finite coordinate differential is an actual linear equivalence at simple spectrum. -/
def schurCoordinateDifferentialEquiv {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (hdiag : Function.Injective (fun i => T i i)) :
    SchurCoordinates n ≃ₗ[ℝ] SchurCoordinates n :=
  (schurCoordinateDifferential T).equivOfDetNeZero
    (ne_of_gt (det_schurCoordinateDifferential_pos T hT hdiag))

@[simp] theorem schurCoordinateDifferentialEquiv_apply {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (hdiag : Function.Injective (fun i => T i i)) (p : SchurCoordinates n) :
    schurCoordinateDifferentialEquiv T hT hdiag p = schurCoordinateDifferential T p := rfl

/-- The actual matrix-valued differential is invertible at simple spectrum. -/
def schurDifferentialEquiv {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (hdiag : Function.Injective (fun i => T i i)) :
    SchurCoordinates n ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (schurCoordinateDifferentialEquiv T hT hdiag).trans
    (schurMatrixCoordinates.restrictScalars ℝ).symm

@[simp] theorem schurDifferentialEquiv_apply {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (hdiag : Function.Injective (fun i => T i i)) (p : SchurCoordinates n) :
    schurDifferentialEquiv T hT hdiag p = schurDifferential T p := by
  change (schurMatrixCoordinates.restrictScalars ℝ).symm
    ((schurMatrixCoordinates.restrictScalars ℝ) (schurDifferential T p)) = _
  exact (schurMatrixCoordinates.restrictScalars ℝ).symm_apply_apply _

/-- The continuous linear differential equivalence used by an inverse-function theorem. -/
def schurDifferentialContinuousLinearEquiv {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (hdiag : Function.Injective (fun i => T i i)) :
    SchurCoordinates n ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (schurDifferentialEquiv T hT hdiag).toContinuousLinearEquiv

@[simp] theorem schurDifferentialContinuousLinearEquiv_apply {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (hdiag : Function.Injective (fun i => T i i)) (p : SchurCoordinates n) :
    schurDifferentialContinuousLinearEquiv T hT hdiag p = schurDifferential T p :=
  schurDifferentialEquiv_apply T hT hdiag p

end HeatFlow
