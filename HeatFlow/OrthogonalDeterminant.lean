module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace HeatFlow

variable {n E : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace E]

/-- The evaluation matrix of a finite family at an ordered particle configuration. -/
def basisEvaluationMatrix (f : n → E → ℂ) (z : n → E) : Matrix n n ℂ :=
  Matrix.of fun i j => f j (z i)

/-- A permutation term in the evaluation determinant. -/
def basisPermutationProduct (f : n → E → ℂ) (s : Equiv.Perm n) (z : n → E) : ℂ :=
  ∏ i, f (s i) (z i)

omit [MeasurableSpace E] in
/-- The row-product Leibniz formula for the evaluation determinant. -/
theorem det_basisEvaluationMatrix (f : n → E → ℂ) (z : n → E) :
    (basisEvaluationMatrix f z).det =
      ∑ s : Equiv.Perm n, ((Equiv.Perm.sign s : ℤ) : ℂ) * basisPermutationProduct f s z := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

omit [DecidableEq n] in
/-- Product integrability for two permutation terms of a finite evaluation determinant. -/
theorem integrable_basisPermutationProduct_mul_star (μ : Measure E) [SigmaFinite μ]
    (f : n → E → ℂ) (hI : ∀ i j, Integrable (fun x => f i x * star (f j x)) μ)
    (s t : Equiv.Perm n) :
    Integrable (fun z => basisPermutationProduct f s z * star (basisPermutationProduct f t z))
      (Measure.pi fun _ : n => μ) := by
  simpa only [basisPermutationProduct, star_prod, ← Finset.prod_mul_distrib] using
    Integrable.fintype_prod_dep (fun i => hI (s i) (t i))

/-- Permutation terms are orthogonal under the actual product measure. -/
theorem integral_basisPermutationProduct_mul_star (μ : Measure E) [SigmaFinite μ]
    (f : n → E → ℂ) (weight : n → ℂ)
    (hO : ∀ i j, (∫ x, f i x * star (f j x) ∂μ) = if i = j then weight i else 0)
    (s t : Equiv.Perm n) :
    (∫ z, basisPermutationProduct f s z * star (basisPermutationProduct f t z)
      ∂Measure.pi (fun _ : n => μ)) = if s = t then ∏ i, weight i else 0 := by
  simp only [basisPermutationProduct, star_prod, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => f (s i) x * star (f (t i) x))
    (μ := fun _ : n => μ)]
  simp_rw [hO]
  by_cases he : s = t
  · subst t
    simp only [ite_true]
    exact Equiv.prod_comp s weight
  · simp only [he, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := not_forall.mp (fun hh => he (Equiv.ext hh))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [MeasurableSpace E] in
private theorem determinant_mul_star_expansion (f : n → E → ℂ) (z : n → E) :
    (basisEvaluationMatrix f z).det * star (basisEvaluationMatrix f z).det =
      ∑ s : Equiv.Perm n, ∑ t : Equiv.Perm n,
        (((Equiv.Perm.sign s : ℤ) : ℂ) * star (((Equiv.Perm.sign t : ℤ) : ℂ))) *
          (basisPermutationProduct f s z * star (basisPermutationProduct f t z)) := by
  rw [det_basisEvaluationMatrix, star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [star_mul]
  ring

/-- The squared evaluation determinant is genuinely integrable. -/
theorem integrable_det_basisEvaluationMatrix_mul_star (μ : Measure E) [SigmaFinite μ]
    (f : n → E → ℂ) (hI : ∀ i j, Integrable (fun x => f i x * star (f j x)) μ) :
    Integrable (fun z => (basisEvaluationMatrix f z).det * star (basisEvaluationMatrix f z).det)
      (Measure.pi fun _ : n => μ) := by
  simp_rw [determinant_mul_star_expansion]
  apply integrable_finsetSum
  intro s hs
  apply integrable_finsetSum
  intro t ht
  exact (integrable_basisPermutationProduct_mul_star μ f hI s t).const_mul _

/-- Finite determinant normalization from actual product integration and orthogonality. -/
theorem integral_det_basisEvaluationMatrix_mul_star (μ : Measure E) [SigmaFinite μ]
    (f : n → E → ℂ) (weight : n → ℂ)
    (hI : ∀ i j, Integrable (fun x => f i x * star (f j x)) μ)
    (hO : ∀ i j, (∫ x, f i x * star (f j x) ∂μ) = if i = j then weight i else 0) :
    (∫ z, (basisEvaluationMatrix f z).det * star (basisEvaluationMatrix f z).det
      ∂Measure.pi (fun _ : n => μ)) =
      (Fintype.card n).factorial * ∏ i, weight i := by
  simp_rw [determinant_mul_star_expansion]
  rw [integral_finsetSum]
  · have hsign (s : Equiv.Perm n) :
        (((Equiv.Perm.sign s : ℤ) : ℂ) * (((Equiv.Perm.sign s : ℤ) : ℂ))) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h]
    simp_rw [integral_finsetSum Finset.univ (fun t ht =>
      (integrable_basisPermutationProduct_mul_star μ f hI _ t).const_mul _),
      integral_const_mul, integral_basisPermutationProduct_mul_star μ f weight hO]
    simp only [mul_ite, mul_zero]
    simp [hsign, Fintype.card_perm, nsmul_eq_mul]
  · intro s hs
    apply integrable_finsetSum
    intro t ht
    exact (integrable_basisPermutationProduct_mul_star μ f hI s t).const_mul _

/-- Real squared-norm form of finite determinant normalization. -/
theorem integral_norm_sq_det_basisEvaluationMatrix (μ : Measure E) [SigmaFinite μ]
    (f : n → E → ℂ) (weight : n → ℝ)
    (hI : ∀ i j, Integrable (fun x => f i x * star (f j x)) μ)
    (hO : ∀ i j, (∫ x, f i x * star (f j x) ∂μ) = if i = j then (weight i : ℂ) else 0) :
    (∫ z, ‖(basisEvaluationMatrix f z).det‖ ^ 2 ∂Measure.pi (fun _ : n => μ)) =
      (Fintype.card n).factorial * ∏ i, weight i := by
  have h := integral_det_basisEvaluationMatrix_mul_star μ f (fun i => (weight i : ℂ)) hI hO
  have hm (z : n → E) : (basisEvaluationMatrix f z).det * star (basisEvaluationMatrix f z).det =
      ((‖(basisEvaluationMatrix f z).det‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj', Complex.ofReal_pow]
  simp_rw [hm] at h
  rw [integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

end HeatFlow
