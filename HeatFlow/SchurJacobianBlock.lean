module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Tactic

/-!
The finite algebraic lower block in the differential of a Schur coordinate map.
This file does not assert a global Schur change-of-variables or chart Jacobian.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace HeatFlow

/-- Strictly lower coordinates, ordered by increasing row and decreasing column. -/
def SchurLowerIndex (n : ℕ) :=
  {p : Fin n ×ₗ (Fin n)ᵒᵈ // OrderDual.ofDual (ofLex p).2 < (ofLex p).1}

deriving instance Fintype, DecidableEq, LinearOrder for SchurLowerIndex

namespace SchurLowerIndex

def row {n : ℕ} (p : SchurLowerIndex n) : Fin n := (ofLex p.val).1
def col {n : ℕ} (p : SchurLowerIndex n) : Fin n := (ofLex p.val).2

theorem col_lt_row {n : ℕ} (p : SchurLowerIndex n) : p.col < p.row := p.property

def mk {n : ℕ} (i j : Fin n) (h : j < i) : SchurLowerIndex n :=
  ⟨toLex (i, OrderDual.toDual j), h⟩

@[simp] theorem row_mk {n : ℕ} (i j : Fin n) (h : j < i) : (mk i j h).row = i := rfl
@[simp] theorem col_mk {n : ℕ} (i j : Fin n) (h : j < i) : (mk i j h).col = j := rfl

@[ext] theorem ext {n : ℕ} {p q : SchurLowerIndex n}
    (hr : p.row = q.row) (hc : p.col = q.col) : p = q := by
  apply Subtype.ext
  exact Prod.ext hr hc

theorem lt_iff {n : ℕ} (p q : SchurLowerIndex n) :
    p < q ↔ p.row < q.row ∨ p.row = q.row ∧ q.col < p.col := by
  exact Prod.Lex.lt_iff

end SchurLowerIndex

/-- Reindex strict lower entries by column and then row. -/
def schurLowerIndexEquivSigma (n : ℕ) :
    SchurLowerIndex n ≃ (Σ j : Fin n, {i : Fin n // j < i}) where
  toFun p := ⟨p.col, p.row, p.col_lt_row⟩
  invFun p := SchurLowerIndex.mk p.2.val p.1 p.2.property
  left_inv p := by apply SchurLowerIndex.ext <;> rfl
  right_inv p := by cases p; rfl

theorem prod_schurLowerIndex {n : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin n → Fin n → M) :
    (∏ p : SchurLowerIndex n, f p.col p.row) =
      ∏ j : Fin n, ∏ i ∈ Finset.Ioi j, f j i := by
  calc
    _ = ∏ p : (Σ j : Fin n, {i : Fin n // j < i}), f p.1 p.2.val :=
      Fintype.prod_equiv (schurLowerIndexEquivSigma n) _ _ (fun _ => rfl)
    _ = ∏ j : Fin n, ∏ i : {i : Fin n // j < i}, f j i.val := by
      rw [Fintype.prod_sigma]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j hj
      exact (Finset.prod_subtype (Finset.Ioi j) (by simp) (f j)).symm

/-- The modulus agrees with the standard Vandermonde convention, independently of signs. -/
theorem norm_prod_schurLowerIndex_sub {n : ℕ} (v : Fin n → ℂ) :
    ‖∏ p : SchurLowerIndex n, (v p.col - v p.row)‖ =
      ‖(Matrix.vandermonde v).det‖ := by
  rw [prod_schurLowerIndex (fun i j => v i - v j), Matrix.det_vandermonde]
  simp only [norm_prod]
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  exact norm_sub_rev _ _

/-- Extraction of strictly lower coordinates. -/
def schurLowerCoordinates {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (SchurLowerIndex n → ℂ) where
  toFun A p := A p.row p.col
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Embed lower coordinates as a matrix with all other entries zero. -/
def schurLowerEmbedding {n : ℕ} :
    (SchurLowerIndex n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun v i j := if h : j < i then v (SchurLowerIndex.mk i j h) else 0
  map_add' v w := by
    ext i j
    change (if h : j < i then (v + w) (SchurLowerIndex.mk i j h) else 0) =
      (if h : j < i then v (SchurLowerIndex.mk i j h) else 0) +
      (if h : j < i then w (SchurLowerIndex.mk i j h) else 0)
    split_ifs <;> simp
  map_smul' c v := by
    ext i j
    change (if h : j < i then (c • v) (SchurLowerIndex.mk i j h) else 0) =
      c • (if h : j < i then v (SchurLowerIndex.mk i j h) else 0)
    split_ifs <;> simp

@[simp] theorem schurLowerCoordinates_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (p : SchurLowerIndex n) :
    schurLowerCoordinates A p = A p.row p.col := rfl

@[simp] theorem schurLowerEmbedding_apply {n : ℕ}
    (v : SchurLowerIndex n → ℂ) (i j : Fin n) :
    schurLowerEmbedding v i j =
      if h : j < i then v (SchurLowerIndex.mk i j h) else 0 := rfl

@[simp] theorem schurLowerCoordinates_embedding {n : ℕ}
    (v : SchurLowerIndex n → ℂ) :
    schurLowerCoordinates (schurLowerEmbedding v) = v := by
  funext p
  rw [schurLowerCoordinates_apply, schurLowerEmbedding_apply, dite_eq_left p.col_lt_row]
  congr 1

@[simp] theorem schurLowerEmbedding_single {n : ℕ} (q : SchurLowerIndex n) :
    schurLowerEmbedding (Pi.single q 1) = Matrix.single q.row q.col 1 := by
  ext i j
  by_cases h : j < i
  · rw [schurLowerEmbedding_apply, dite_eq_left h]
    simp only [Pi.single_apply, Matrix.single_apply]
    have he : SchurLowerIndex.mk i j h = q ↔ i = q.row ∧ j = q.col := by
      constructor
      · intro he
        exact ⟨congrArg SchurLowerIndex.row he, congrArg SchurLowerIndex.col he⟩
      · rintro ⟨rfl, rfl⟩
        apply SchurLowerIndex.ext <;> rfl
    simp [he, eq_comm]
  · have hne : ¬(i = q.row ∧ j = q.col) := by
      rintro ⟨rfl, rfl⟩
      exact h q.col_lt_row
    simp [schurLowerEmbedding_apply, h, hne, eq_comm]

/-- The full matrix commutator, with the sign convention `[A,T]=A*T-T*A`. -/
def schurCommutatorMap {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun A := A * T - T * A
  map_add' A B := by
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' c A := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, RingHom.id_apply]

/-- The actual commutator followed by lower-coordinate extraction. -/
def schurLowerCommutatorMap {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    (SchurLowerIndex n → ℂ) →ₗ[ℂ] (SchurLowerIndex n → ℂ) :=
  schurLowerCoordinates ∘ₗ schurCommutatorMap T ∘ₗ schurLowerEmbedding

/-- For triangular `T`, upper and diagonal entries of `A` do not affect the lower block. -/
theorem schurLowerCoordinates_commutator_eq {n : ℕ}
    (T A : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular) :
    schurLowerCoordinates (A * T - T * A) =
      schurLowerCommutatorMap T (schurLowerCoordinates A) := by
  funext p
  change (A * T - T * A) p.row p.col =
    (schurLowerEmbedding (schurLowerCoordinates A) * T -
      T * schurLowerEmbedding (schurLowerCoordinates A)) p.row p.col
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    by_cases h : k < p.row
    · simp [schurLowerEmbedding_apply, schurLowerCoordinates_apply, h]
    · have hz : T k p.col = 0 := hT (lt_of_lt_of_le p.col_lt_row (le_of_not_gt h))
      simp [hz]
  · apply Finset.sum_congr rfl
    intro k hk
    by_cases h : p.col < k
    · simp [schurLowerEmbedding_apply, schurLowerCoordinates_apply, h]
    · have hz : T p.row k = 0 := hT (lt_of_le_of_lt (le_of_not_gt h) p.col_lt_row)
      simp [hz]

/-- The lower-coordinate coefficient matrix of `A ↦ A*T-T*A`. -/
def schurLowerBlock {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (SchurLowerIndex n) (SchurLowerIndex n) ℂ :=
  fun p q => (if p.row = q.row then T q.col p.col else 0) -
    (if p.col = q.col then T p.row q.row else 0)

/-- The corresponding complex linear map on strictly lower coordinates. -/
def schurLowerBlockMap {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    (SchurLowerIndex n → ℂ) →ₗ[ℂ] (SchurLowerIndex n → ℂ) :=
  Matrix.toLin' (schurLowerBlock T)

/-- The explicit coefficient matrix is exactly the matrix of the lower commutator. -/
theorem toMatrix_schurLowerCommutatorMap {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.toMatrix' (schurLowerCommutatorMap T) = schurLowerBlock T := by
  ext p q
  rw [LinearMap.toMatrix'_apply]
  change (schurLowerEmbedding (Pi.single q 1) * T -
    T * schurLowerEmbedding (Pi.single q 1)) p.row p.col = _
  rw [schurLowerEmbedding_single]
  simp only [Matrix.sub_apply, schurLowerBlock]
  congr 1
  · by_cases h : p.row = q.row
    · rw [h]
      simp
    · simp [Matrix.single_mul_apply_of_ne, h]
  · by_cases h : p.col = q.col
    · rw [h]
      simp
    · simp [Matrix.mul_single_apply_of_ne, h]

theorem schurLowerCommutatorMap_eq_blockMap {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) :
    schurLowerCommutatorMap T = schurLowerBlockMap T := by
  rw [schurLowerBlockMap, ← toMatrix_schurLowerCommutatorMap,
    Matrix.toLin'_toMatrix']

@[simp] theorem schurLowerBlock_diagonal {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (p : SchurLowerIndex n) :
    schurLowerBlock T p p = T p.col p.col - T p.row p.row := by
  simp [schurLowerBlock]

theorem schurLowerBlock_isUpperTriangular {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular) :
    (schurLowerBlock T).IsUpperTriangular := by
  intro p q hqp
  rcases (SchurLowerIndex.lt_iff q p).mp hqp with hrow | ⟨hrow, hcol⟩
  · have hr : p.row ≠ q.row := ne_of_gt hrow
    have hz : T p.row q.row = 0 := hT hrow
    simp [schurLowerBlock, hr, hz]
  · have hz : T q.col p.col = 0 := hT hcol
    have hc : p.col ≠ q.col := ne_of_lt hcol
    simp [schurLowerBlock, hz, hc]

/-- Every non-diagonal coupling comes from an earlier column in the same row,
or a later row in the same column. -/
theorem schurLowerBlock_offDiagonal_support {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular)
    (p q : SchurLowerIndex n) (hpq : p ≠ q) (hnz : schurLowerBlock T p q ≠ 0) :
    (p.row = q.row ∧ q.col < p.col) ∨ (p.col = q.col ∧ p.row < q.row) := by
  by_cases hr : p.row = q.row
  · have hc : p.col ≠ q.col := fun hc => hpq (SchurLowerIndex.ext hr hc)
    left
    refine ⟨hr, ?_⟩
    by_contra hlt
    have hz : T q.col p.col = 0 := hT (lt_of_le_of_ne (le_of_not_gt hlt) hc)
    exact hnz (by simp [schurLowerBlock, hr, hc, hz])
  · by_cases hc : p.col = q.col
    · right
      refine ⟨hc, ?_⟩
      by_contra hlt
      have hz : T p.row q.row = 0 := hT (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hr))
      exact hnz (by simp [schurLowerBlock, hr, hc, hz])
    · exact False.elim (hnz (by simp [schurLowerBlock, hr, hc]))

/-- The lower output for an arbitrary variation is obtained from the explicit block. -/
theorem schurLowerCoordinates_commutator_eq_blockMap {n : ℕ}
    (T A : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular) :
    schurLowerCoordinates (A * T - T * A) =
      schurLowerBlockMap T (schurLowerCoordinates A) := by
  rw [schurLowerCoordinates_commutator_eq T A hT,
    schurLowerCommutatorMap_eq_blockMap]

/-- The complex determinant of the lower commutator block. -/
theorem det_schurLowerBlock {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : T.IsUpperTriangular) :
    (schurLowerBlock T).det =
      ∏ p : SchurLowerIndex n, (T p.col p.col - T p.row p.row) := by
  rw [Matrix.det_of_isUpperTriangular (schurLowerBlock_isUpperTriangular T hT)]
  simp

theorem det_schurLowerBlockMap {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : T.IsUpperTriangular) :
    (schurLowerBlockMap T).det =
      ∏ p : SchurLowerIndex n, (T p.col p.col - T p.row p.row) := by
  rw [schurLowerBlockMap, LinearMap.det_toLin', det_schurLowerBlock T hT]

theorem det_schurLowerCommutatorMap {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : T.IsUpperTriangular) :
    (schurLowerCommutatorMap T).det =
      ∏ p : SchurLowerIndex n, (T p.col p.col - T p.row p.row) := by
  rw [schurLowerCommutatorMap_eq_blockMap, det_schurLowerBlockMap T hT]

/-- The real determinant of the algebraic block is the squared Vandermonde modulus. -/
theorem det_schurLowerBlockMap_restrictScalars {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular) :
    ((schurLowerBlockMap T).restrictScalars ℝ).det =
      ‖∏ p : SchurLowerIndex n, (T p.col p.col - T p.row p.row)‖ ^ 2 := by
  rw [LinearMap.det_restrictScalars, det_schurLowerBlockMap T hT,
    Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/-- Literal standard-Vandermonde form of the real algebraic block determinant. -/
theorem det_schurLowerBlockMap_restrictScalars_eq_vandermonde {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular) :
    ((schurLowerBlockMap T).restrictScalars ℝ).det =
      ‖(Matrix.vandermonde (fun i => T i i)).det‖ ^ 2 := by
  rw [det_schurLowerBlockMap_restrictScalars T hT]
  exact congrArg (fun x : ℝ => x ^ 2)
    (norm_prod_schurLowerIndex_sub (fun i => T i i))

/-- The actual lower commutator has the same real determinant. -/
theorem det_schurLowerCommutatorMap_restrictScalars {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular) :
    ((schurLowerCommutatorMap T).restrictScalars ℝ).det =
      ‖(Matrix.vandermonde (fun i => T i i)).det‖ ^ 2 := by
  rw [schurLowerCommutatorMap_eq_blockMap,
    det_schurLowerBlockMap_restrictScalars_eq_vandermonde T hT]

end HeatFlow
