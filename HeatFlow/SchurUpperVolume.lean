module

public import HeatFlow.SchurDifferential
public import HeatFlow.EllipticTriangularDensity
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.Fintype.Prod

/-! Diagonal/strict-upper coordinate volume and exact finite Gaussian separation. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix

namespace HeatFlow

def SchurStrictUpperIndex (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

deriving instance Fintype, DecidableEq for SchurStrictUpperIndex

namespace SchurStrictUpperIndex

def row {n : ℕ} (p : SchurStrictUpperIndex n) : Fin n := p.val.1
def col {n : ℕ} (p : SchurStrictUpperIndex n) : Fin n := p.val.2

theorem row_lt_col {n : ℕ} (p : SchurStrictUpperIndex n) : p.row < p.col := p.property

def mk {n : ℕ} (i j : Fin n) (h : i < j) : SchurStrictUpperIndex n := ⟨(i,j), h⟩

@[simp] theorem row_mk {n : ℕ} (i j : Fin n) (h : i < j) : (mk i j h).row = i := rfl
@[simp] theorem col_mk {n : ℕ} (i j : Fin n) (h : i < j) : (mk i j h).col = j := rfl

@[ext] theorem ext {n : ℕ} {p q : SchurStrictUpperIndex n}
    (hr : p.row = q.row) (hc : p.col = q.col) : p = q :=
  Subtype.ext (Prod.ext hr hc)

end SchurStrictUpperIndex

@[simp] theorem card_schurStrictUpperIndex (n : ℕ) :
    Fintype.card (SchurStrictUpperIndex n) = n.choose 2 := by
  change Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2
  rw [Fintype.card_subtype]
  simpa using (Fintype.card_product_filter_lt (α := Fin n))

/-- Split upper triangular coordinates into the diagonal and strict upper entries. -/
def schurUpperSplit {n : ℕ} : (SchurUpperIndex n → ℂ) ≃ₗ[ℂ]
    ((Fin n → ℂ) × (SchurStrictUpperIndex n → ℂ)) where
  toFun v := (fun i => v (SchurUpperIndex.mk i i le_rfl),
    fun p => v (SchurUpperIndex.mk p.row p.col p.row_lt_col.le))
  invFun p q := if h : q.row = q.col then p.1 q.row
    else p.2 (SchurStrictUpperIndex.mk q.row q.col (lt_of_le_of_ne q.row_le_col h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    funext q
    by_cases h : q.row = q.col
    · simp only [h, dite_eq_left]
      congr 1
      apply SchurUpperIndex.ext <;> simp [h]
    · simp only [h, SchurStrictUpperIndex.row_mk,
        SchurStrictUpperIndex.col_mk]
      rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      simp
    · funext q
      change (if h : q.row = q.col then p.1 q.row else
        p.2 (SchurStrictUpperIndex.mk q.row q.col _)) = p.2 q
      rw [dite_eq_right (ne_of_lt q.row_lt_col)]
      rfl

private def schurUpperDiagonalIndexEquiv (n : ℕ) :
    {p : SchurUpperIndex n // p.row = p.col} ≃ Fin n where
  toFun p := p.val.row
  invFun i := ⟨SchurUpperIndex.mk i i le_rfl, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply SchurUpperIndex.ext
    · rfl
    · exact p.property
  right_inv _ := rfl

private def schurUpperStrictIndexEquiv (n : ℕ) :
    {p : SchurUpperIndex n // ¬p.row = p.col} ≃ SchurStrictUpperIndex n where
  toFun p := SchurStrictUpperIndex.mk p.val.row p.val.col
    (lt_of_le_of_ne p.val.row_le_col p.property)
  invFun p := ⟨SchurUpperIndex.mk p.row p.col p.row_lt_col.le, ne_of_lt p.row_lt_col⟩
  left_inv _p := rfl
  right_inv _p := rfl

/-- The split uses ordinary product Lebesgue measure with no Jacobian factor. -/
theorem measurePreserving_schurUpperSplit (n : ℕ) :
    MeasurePreserving (schurUpperSplit (n := n)) volume volume := by
  let p : SchurUpperIndex n → Prop := fun q => q.row = q.col
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : SchurUpperIndex n => ℂ) p
  let d := schurUpperDiagonalIndexEquiv n
  let u := schurUpperStrictIndexEquiv n
  let ed := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℂ) d
  let eu := MeasurableEquiv.piCongrLeft (fun _ : SchurStrictUpperIndex n => ℂ) u
  have hm := volume_preserving_piEquivPiSubtypeProd (fun _ : SchurUpperIndex n => ℂ) p
  have hd := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℂ) d
  have hu := volume_measurePreserving_piCongrLeft (fun _ : SchurStrictUpperIndex n => ℂ) u
  have he : (schurUpperSplit (n := n) : _ → _) = (fun q => (ed q.1, eu q.2)) ∘ e := by
    funext v
    apply Prod.ext
    · funext i
      obtain ⟨j, rfl⟩ := d.surjective i
      change v (SchurUpperIndex.mk (d j) (d j) le_rfl) = ed (e v).1 (d j)
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      change v (SchurUpperIndex.mk j.val.row j.val.row le_rfl) = v j.val
      congr 1
      apply SchurUpperIndex.ext
      · rfl
      · exact j.property
    · funext i
      obtain ⟨j, rfl⟩ := u.surjective i
      change v (SchurUpperIndex.mk (u j).row (u j).col _) = eu (e v).2 (u j)
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
  rw [he]
  exact (hd.prod hu).comp hm

/-- Reconstruct an upper triangular matrix from its diagonal and strict upper entries. -/
def schurUpperMatrix {n : ℕ} (z : Fin n → ℂ) (u : SchurStrictUpperIndex n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  schurUpperOfCoordinates (schurUpperSplit.symm (z, u))

@[simp] theorem schurUpperMatrix_diagonal {n : ℕ}
    (z : Fin n → ℂ) (u : SchurStrictUpperIndex n → ℂ) (i : Fin n) :
    schurUpperMatrix z u i i = z i := by
  simp [schurUpperMatrix, schurUpperOfCoordinates_apply, schurUpperSplit]

@[simp] theorem schurUpperMatrix_strictUpper {n : ℕ}
    (z : Fin n → ℂ) (u : SchurStrictUpperIndex n → ℂ) (p : SchurStrictUpperIndex n) :
    schurUpperMatrix z u p.row p.col = u p := by
  simp [schurUpperMatrix, schurUpperOfCoordinates_apply, p.row_lt_col.le,
    schurUpperSplit, ne_of_lt p.row_lt_col]
  congr 1

theorem schurUpperMatrix_isUpperTriangular {n : ℕ}
    (z : Fin n → ℂ) (u : SchurStrictUpperIndex n → ℂ) :
    (schurUpperMatrix z u).IsUpperTriangular :=
  schurUpperOfCoordinates_isUpperTriangular _

/-- The strict upper energy depends only on the strict upper coordinates. -/
theorem ellipticStrictUpperEnergy_schurUpperMatrix (N : Size)
    (z : Fin (N : ℕ) → ℂ) (u : SchurStrictUpperIndex (N : ℕ) → ℂ) :
    ellipticStrictUpperEnergy N (schurUpperMatrix z u) =
      ∑ p : SchurStrictUpperIndex (N : ℕ), ‖u p‖ ^ 2 := by
  unfold ellipticStrictUpperEnergy
  change (∑ p : Fin (N : ℕ) × Fin (N : ℕ),
    if p.1 < p.2 then ‖schurUpperMatrix z u p.1 p.2‖ ^ 2 else 0) = _
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun q : Fin (N : ℕ) × Fin (N : ℕ) => q.1 < q.2) _ (by simp)]
  change (∑ p : SchurStrictUpperIndex (N : ℕ),
    ‖schurUpperMatrix z u p.row p.col‖ ^ 2) = _
  simp only [schurUpperMatrix_strictUpper]

/-- The scalar circular Gaussian integral in the ambient complex Lebesgue measure. -/
theorem integral_exp_neg_mul_complex_norm_sq (a : ℝ) (ha : 0 < a) :
    (∫ w : ℂ, Real.exp (-a * ‖w‖ ^ 2)) = Real.pi / a := by
  simpa [Complex.finrank_real_complex] using
    (GaussianFourier.integral_rexp_neg_mul_sq_norm ha (V := ℂ))

theorem integrable_exp_neg_mul_complex_norm_sq (a : ℝ) (ha : 0 < a) :
    Integrable (fun w : ℂ => Real.exp (-a * ‖w‖ ^ 2)) := by
  by_contra hi
  have hh := integral_exp_neg_mul_complex_norm_sq a ha
  rw [integral_undef hi] at hh
  exact (ne_of_gt (div_pos Real.pi_pos ha)) hh.symm

/-- Unnormalized circular Gaussian weight on all strict upper entries. -/
def schurStrictUpperGaussian {n : ℕ} (a : ℝ)
    (u : SchurStrictUpperIndex n → ℂ) : ℝ :=
  Real.exp (-a * ∑ p : SchurStrictUpperIndex n, ‖u p‖ ^ 2)

theorem schurStrictUpperGaussian_eq_prod {n : ℕ} (a : ℝ)
    (u : SchurStrictUpperIndex n → ℂ) :
    schurStrictUpperGaussian a u =
      ∏ p : SchurStrictUpperIndex n, Real.exp (-a * ‖u p‖ ^ 2) := by
  rw [schurStrictUpperGaussian, Finset.mul_sum, Real.exp_sum]

theorem integrable_schurStrictUpperGaussian {n : ℕ} (a : ℝ) (ha : 0 < a) :
    Integrable (schurStrictUpperGaussian (n := n) a) := by
  change Integrable (fun u : SchurStrictUpperIndex n → ℂ => schurStrictUpperGaussian a u)
  simp_rw [schurStrictUpperGaussian_eq_prod]
  exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_complex_norm_sq a ha)

/-- Exact Gaussian normalization, including the zero-dimensional case. -/
theorem integral_schurStrictUpperGaussian (n : ℕ) (a : ℝ) (ha : 0 < a) :
    (∫ u : SchurStrictUpperIndex n → ℂ, schurStrictUpperGaussian a u) =
      (Real.pi / a) ^ n.choose 2 := by
  simp_rw [schurStrictUpperGaussian_eq_prod]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (_ : SchurStrictUpperIndex n) (w : ℂ) => Real.exp (-a * ‖w‖ ^ 2))]
  simp only [integral_exp_neg_mul_complex_norm_sq a ha, Finset.prod_const,
    Finset.card_univ, card_schurStrictUpperIndex]

/-- The strict upper factor in the actual elliptic trace-form density. -/
def ellipticSchurUpperFactor (N : Size) (v : ℝ) (c : ℂ)
    (u : SchurStrictUpperIndex (N : ℕ) → ℂ) : ℝ :=
  ((N : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c‖ ^ 2))) ^
    ((N : ℕ) ^ 2 - (N : ℕ)) *
      schurStrictUpperGaussian ((N : ℝ) * v / (v ^ 2 - ‖c‖ ^ 2)) u

/-- Literal separation of diagonal elliptic weights and a diagonal-independent Gaussian factor. -/
theorem ellipticMatrixDensity_schurUpperMatrix (N : Size) (v : ℝ) (c : ℂ)
    (z : Fin (N : ℕ) → ℂ) (u : SchurStrictUpperIndex (N : ℕ) → ℂ) :
    ellipticMatrixDensity N v c (schurUpperMatrix z u) =
      (∏ i : Fin (N : ℕ), ellipticEntryDensity N v c (z i)) *
        ellipticSchurUpperFactor N v c u := by
  rw [ellipticMatrixDensity_upperTriangular N v c _ (schurUpperMatrix_isUpperTriangular z u)]
  simp only [schurUpperMatrix_diagonal, ellipticStrictUpperEnergy_schurUpperMatrix]
  unfold ellipticSchurUpperFactor schurStrictUpperGaussian
  have he : -(N : ℝ) * v * (∑ p : SchurStrictUpperIndex (N : ℕ), ‖u p‖ ^ 2) /
      (v ^ 2 - ‖c‖ ^ 2) =
      -((N : ℝ) * v / (v ^ 2 - ‖c‖ ^ 2)) *
        (∑ p : SchurStrictUpperIndex (N : ℕ), ‖u p‖ ^ 2) := by ring
  rw [he]

private theorem ellipticSchurGaussianRate_pos (N : Size) (v : ℝ) (c : ℂ)
    (hc : ‖c‖ < v) : 0 < (N : ℝ) * v / (v ^ 2 - ‖c‖ ^ 2) := by
  have hv : 0 < v := lt_of_le_of_lt (norm_nonneg c) hc
  have hd : 0 < v ^ 2 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  exact div_pos (mul_pos (by exact_mod_cast N.property) hv) hd

theorem integrable_ellipticSchurUpperFactor (N : Size) (v : ℝ) (c : ℂ)
    (hc : ‖c‖ < v) : Integrable (ellipticSchurUpperFactor N v c) :=
  (integrable_schurStrictUpperGaussian _ (ellipticSchurGaussianRate_pos N v c hc)).const_mul _

/-- Exact finite strict-upper normalization constant for the actual triangular density. -/
theorem integral_ellipticSchurUpperFactor (N : Size) (v : ℝ) (c : ℂ)
    (hc : ‖c‖ < v) :
    (∫ u, ellipticSchurUpperFactor N v c u) =
      ((N : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c‖ ^ 2))) ^
        ((N : ℕ) ^ 2 - (N : ℕ)) *
      (Real.pi / ((N : ℝ) * v / (v ^ 2 - ‖c‖ ^ 2))) ^ (N : ℕ).choose 2 := by
  unfold ellipticSchurUpperFactor
  rw [integral_const_mul,
    integral_schurStrictUpperGaussian _ _ (ellipticSchurGaussianRate_pos N v c hc)]

theorem integral_ellipticSchurUpperFactor_pos (N : Size) (v : ℝ) (c : ℂ)
    (hc : ‖c‖ < v) : 0 < ∫ u, ellipticSchurUpperFactor N v c u := by
  rw [integral_ellipticSchurUpperFactor N v c hc]
  have hv : 0 < v := lt_of_le_of_lt (norm_nonneg c) hc
  have hd : 0 < v ^ 2 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hn : 0 < (N : ℝ) := by exact_mod_cast N.property
  positivity

theorem ellipticSchurUpperFactor_nonneg (N : Size) (v : ℝ) (c : ℂ)
    (u : SchurStrictUpperIndex (N : ℕ) → ℂ) :
    0 ≤ ellipticSchurUpperFactor N v c u := by
  unfold ellipticSchurUpperFactor schurStrictUpperGaussian
  positivity

/-- Integrability after fixing arbitrary diagonal entries is fully discharged. -/
theorem integrable_ellipticMatrixDensity_schurUpperMatrix (N : Size) (v : ℝ) (c : ℂ)
    (hc : ‖c‖ < v) (z : Fin (N : ℕ) → ℂ) :
    Integrable (fun u : SchurStrictUpperIndex (N : ℕ) → ℂ =>
      ellipticMatrixDensity N v c (schurUpperMatrix z u)) := by
  simp_rw [ellipticMatrixDensity_schurUpperMatrix]
  exact (integrable_ellipticSchurUpperFactor N v c hc).const_mul _

/-- Fubini separation at every fixed diagonal, with the actual finite positive
strict-upper integral rather than an abstract normalization assumption. -/
theorem integral_ellipticMatrixDensity_schurUpperMatrix (N : Size) (v : ℝ) (c : ℂ)
    (z : Fin (N : ℕ) → ℂ) :
    (∫ u : SchurStrictUpperIndex (N : ℕ) → ℂ,
      ellipticMatrixDensity N v c (schurUpperMatrix z u)) =
      (∏ i : Fin (N : ℕ), ellipticEntryDensity N v c (z i)) *
        (∫ u, ellipticSchurUpperFactor N v c u) := by
  simp_rw [ellipticMatrixDensity_schurUpperMatrix]
  exact integral_const_mul _ _

/-- The Schur Vandermonde factor is also independent of the strict upper variables. -/
theorem integral_schurVandermonde_mul_density (N : Size) (v : ℝ) (c : ℂ)
    (z : Fin (N : ℕ) → ℂ) :
    (∫ u : SchurStrictUpperIndex (N : ℕ) → ℂ,
      ‖(Matrix.vandermonde z).det‖ ^ 2 *
        ellipticMatrixDensity N v c (schurUpperMatrix z u)) =
      (∫ u, ellipticSchurUpperFactor N v c u) *
        (‖(Matrix.vandermonde z).det‖ ^ 2 *
          ∏ i : Fin (N : ℕ), ellipticEntryDensity N v c (z i)) := by
  rw [integral_const_mul, integral_ellipticMatrixDensity_schurUpperMatrix]
  ring

/-- The integrated strict-upper factor has the simpler circular normalization;
the pseudocovariance cancels exactly. -/
theorem integral_ellipticSchurUpperFactor_simplified (N : Size) (v : ℝ) (c : ℂ)
    (hc : ‖c‖ < v) :
    (∫ u, ellipticSchurUpperFactor N v c u) =
      ((N : ℝ) / (Real.pi * v)) ^ (N : ℕ).choose 2 := by
  have hv : 0 < v := lt_of_le_of_lt (norm_nonneg c) hc
  have hd : 0 < v ^ 2 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hn : 0 < (N : ℝ) := by exact_mod_cast N.property
  have he : (N : ℕ) ^ 2 - (N : ℕ) = 2 * (N : ℕ).choose 2 := by
    rw [Nat.mul_comm 2, Nat.choose_two_right,
      Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self (N : ℕ)),
      Nat.mul_sub_left_distrib, Nat.mul_one, pow_two]
  have hb : ((N : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c‖ ^ 2))) ^ 2 *
      (Real.pi / ((N : ℝ) * v / (v ^ 2 - ‖c‖ ^ 2))) =
      (N : ℝ) / (Real.pi * v) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hd.le, div_div_eq_mul_div]
    field_simp
  rw [integral_ellipticSchurUpperFactor N v c hc, he, pow_mul, ← mul_pow, hb]

end HeatFlow
