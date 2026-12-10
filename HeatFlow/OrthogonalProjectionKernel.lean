module

public import HeatFlow.OrthogonalDeterminant

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped Matrix

namespace HeatFlow

variable {n E : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace E]

/-- The polynomial projection kernel associated with an orthogonal family and its squared norms. -/
def orthogonalProjectionKernel (f : n → E → ℂ) (weight : n → ℂ) (z w : E) : ℂ :=
  ∑ i, f i z * star (f i w) / weight i

omit [MeasurableSpace E] in
/-- The matrix of a full-particle kernel is the weighted evaluation Gram matrix. -/
theorem orthogonalProjectionKernel_matrix (f : n → E → ℂ) (weight : n → ℂ) (z : n → E) :
    Matrix.of (fun i j => orthogonalProjectionKernel f weight (z i) (z j)) =
      basisEvaluationMatrix f z * Matrix.diagonal (fun i => (weight i)⁻¹) *
        (basisEvaluationMatrix f z)ᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, orthogonalProjectionKernel, Matrix.mul_diagonal,
    basisEvaluationMatrix, Matrix.of_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro k hk
  ring

omit [MeasurableSpace E] in
/-- The full-particle projection-kernel determinant is the squared evaluation
determinant divided by the product of the squared basis norms. -/
theorem det_orthogonalProjectionKernel_matrix (f : n → E → ℂ) (weight : n → ℂ) (z : n → E) :
    (Matrix.of (fun i j => orthogonalProjectionKernel f weight (z i) (z j))).det =
      ((basisEvaluationMatrix f z).det * star (basisEvaluationMatrix f z).det) / ∏ i, weight i := by
  rw [orthogonalProjectionKernel_matrix, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_conjTranspose, Finset.prod_inv_distrib]
  ring

omit [DecidableEq n] [MeasurableSpace E] in
private theorem projectionKernel_product_expansion (f : n → E → ℂ) (weight : n → ℂ)
    (z u w : E) :
    orthogonalProjectionKernel f weight z u * orthogonalProjectionKernel f weight u w =
      ∑ i, ∑ j, (f i z * star (f j w) / (weight i * weight j)) * (f j u * star (f i u)) := by
  simp only [orthogonalProjectionKernel]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

omit [DecidableEq n] in
/-- Product integrability required for the projection identity. -/
theorem integrable_orthogonalProjectionKernel_mul (μ : Measure E)
    (f : n → E → ℂ) (weight : n → ℂ)
    (hI : ∀ i j, Integrable (fun u => f i u * star (f j u)) μ) (z w : E) :
    Integrable (fun u => orthogonalProjectionKernel f weight z u *
      orthogonalProjectionKernel f weight u w) μ := by
  simp_rw [projectionKernel_product_expansion]
  apply integrable_finsetSum
  intro i hi
  apply integrable_finsetSum
  intro j hj
  exact (hI j i).const_mul _

/-- Exact reproducing identity under the actual reference measure. -/
theorem integral_orthogonalProjectionKernel_mul (μ : Measure E)
    (f : n → E → ℂ) (weight : n → ℂ) (hweight : ∀ i, weight i ≠ 0)
    (hI : ∀ i j, Integrable (fun u => f i u * star (f j u)) μ)
    (hO : ∀ i j, (∫ u, f i u * star (f j u) ∂μ) = if i = j then weight i else 0)
    (z w : E) :
    (∫ u, orthogonalProjectionKernel f weight z u * orthogonalProjectionKernel f weight u w ∂μ) =
      orthogonalProjectionKernel f weight z w := by
  simp_rw [projectionKernel_product_expansion]
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum Finset.univ (fun j hj => (hI j _).const_mul _),
      integral_const_mul, hO]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    unfold orthogonalProjectionKernel
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [hweight i]
  · intro i hi
    apply integrable_finsetSum
    intro j hj
    exact (hI j i).const_mul _

/-- The finite projection kernel has trace equal to the number of basis functions. -/
theorem integral_orthogonalProjectionKernel_diagonal (μ : Measure E)
    (f : n → E → ℂ) (weight : n → ℂ) (hweight : ∀ i, weight i ≠ 0)
    (hI : ∀ i j, Integrable (fun u => f i u * star (f j u)) μ)
    (hO : ∀ i j, (∫ u, f i u * star (f j u) ∂μ) = if i = j then weight i else 0) :
    (∫ u, orthogonalProjectionKernel f weight u u ∂μ) = (Fintype.card n : ℂ) := by
  unfold orthogonalProjectionKernel
  rw [integral_finsetSum Finset.univ (fun i hi => (hI i i).div_const _)]
  simp_rw [integral_div, hO]
  simp [hweight]

end HeatFlow
