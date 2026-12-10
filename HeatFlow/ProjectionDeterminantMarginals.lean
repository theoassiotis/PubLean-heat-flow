module

public import HeatFlow.BorderedDeterminant
public import HeatFlow.EllipticProjectionKernel

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace HeatFlow

variable {E : Type*} [MeasurableSpace E]

/-- The kernel determinant at a finite ordered configuration. -/
def kernelConfigurationDeterminant (K : E → E → ℂ) {m : ℕ} (x : Fin m → E) : ℂ :=
  (Matrix.of fun i j => K (x i) (x j)).det

omit [MeasurableSpace E] in
private theorem kernel_matrix_cons {m : ℕ} (K : E → E → ℂ) (x : Fin m → E) (u : E) :
    Matrix.of (fun i j : Fin (m + 1) => K ((Fin.cons u x : Fin (m + 1) → E) i) ((Fin.cons u x : Fin (m + 1) → E) j)) =
      borderedMatrix (Matrix.of fun i j => K (x i) (x j))
        (fun i => K (x i) u) (fun j => K u (x j)) (K u u) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

/-- The correction term in the bordered determinant is integrable from the actual kernel products. -/
theorem integrable_kernel_updateRow_correction (μ : Measure E) (K : E → E → ℂ)
    (hI : ∀ z w, Integrable (fun u => K z u * K u w) μ)
    {m : ℕ} (x : Fin m → E) (i : Fin m) :
    Integrable (fun u => K (x i) u *
      ((Matrix.of fun r s => K (x r) (x s)).updateRow i (fun j => K u (x j))).det) μ := by
  simp_rw [det_updateRow_eq_sum_adjugate, Finset.mul_sum]
  apply integrable_finsetSum
  intro j hj
  have he (u : E) : K (x i) u * (K u (x j) *
      (Matrix.of fun r s => K (x r) (x s)).adjugate j i) =
      (K (x i) u * K u (x j)) * (Matrix.of fun r s => K (x r) (x s)).adjugate j i := by ring
  simp_rw [he]
  exact (hI (x i) (x j)).mul_const _

/-- Reproduction integrates each bordered correction back to the unchanged smaller determinant. -/
theorem integral_kernel_updateRow_correction (μ : Measure E) (K : E → E → ℂ)
    (hI : ∀ z w, Integrable (fun u => K z u * K u w) μ)
    (hP : ∀ z w, (∫ u, K z u * K u w ∂μ) = K z w)
    {m : ℕ} (x : Fin m → E) (i : Fin m) :
    (∫ u, K (x i) u *
      ((Matrix.of fun r s => K (x r) (x s)).updateRow i (fun j => K u (x j))).det ∂μ) =
      kernelConfigurationDeterminant K x := by
  simp_rw [det_updateRow_eq_sum_adjugate, Finset.mul_sum]
  have he (j : Fin m) (u : E) : K (x i) u * (K u (x j) *
      (Matrix.of fun r s => K (x r) (x s)).adjugate j i) =
      (K (x i) u * K u (x j)) * (Matrix.of fun r s => K (x r) (x s)).adjugate j i := by ring
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun j hj => (hI (x i) (x j)).mul_const _)]
  simp_rw [integral_mul_const, hP]
  exact (Matrix.det_eq_sum_mul_adjugate_row (Matrix.of fun r s => K (x r) (x s)) i).symm

/-- Integrability for adding one variable to a finite projection determinant. -/
theorem integrable_kernelConfigurationDeterminant_cons (μ : Measure E) (K : E → E → ℂ)
    (hD : Integrable (fun u => K u u) μ)
    (hI : ∀ z w, Integrable (fun u => K z u * K u w) μ)
    {m : ℕ} (x : Fin m → E) :
    Integrable (fun u => kernelConfigurationDeterminant K (Fin.cons u x)) μ := by
  simp only [kernelConfigurationDeterminant, kernel_matrix_cons, det_borderedMatrix]
  exact (hD.mul_const _).sub (integrable_finsetSum Finset.univ
    (fun i hi => integrable_kernel_updateRow_correction μ K hI x i))

/-- Exact finite-rank projection determinant marginal recursion. -/
theorem integral_kernelConfigurationDeterminant_cons (μ : Measure E) (K : E → E → ℂ) (rank : ℂ)
    (hD : Integrable (fun u => K u u) μ) (htrace : (∫ u, K u u ∂μ) = rank)
    (hI : ∀ z w, Integrable (fun u => K z u * K u w) μ)
    (hP : ∀ z w, (∫ u, K z u * K u w ∂μ) = K z w)
    {m : ℕ} (x : Fin m → E) :
    (∫ u, kernelConfigurationDeterminant K (Fin.cons u x) ∂μ) =
      (rank - (m : ℂ)) * kernelConfigurationDeterminant K x := by
  have he (u : E) : kernelConfigurationDeterminant K (Fin.cons u x) =
      K u u * kernelConfigurationDeterminant K x -
      ∑ i : Fin m, K (x i) u *
        ((Matrix.of fun r s => K (x r) (x s)).updateRow i (fun j => K u (x j))).det := by
    rw [kernelConfigurationDeterminant, kernel_matrix_cons, det_borderedMatrix]
    rfl
  simp_rw [he]
  rw [integral_sub (hD.mul_const _) (integrable_finsetSum Finset.univ
      (fun i hi => integrable_kernel_updateRow_correction μ K hI x i)),
    integral_mul_const, htrace,
    integral_finsetSum Finset.univ (fun i hi => integrable_kernel_updateRow_correction μ K hI x i)]
  simp_rw [integral_kernel_updateRow_correction μ K hI hP]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The actual elliptic polynomial kernel has an integrable diagonal. -/
theorem integrable_ellipticProjectionKernel_diagonal (N : Size) (c : ℂ) :
    Integrable (fun u => ellipticProjectionKernel N c u u) (ellipticParticleReference N c) := by
  unfold ellipticProjectionKernel orthogonalProjectionKernel
  apply integrable_finsetSum
  intro k hk
  exact (integrable_ellipticScalarGaussian_polynomial_mul_star _ _
    (heatHermite N c k) (heatHermite N c k)).div_const _

/-- Literal one-particle integration recursion for the actual finite elliptic kernel. -/
theorem integral_ellipticProjectionKernelDeterminant_cons (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    {m : ℕ} (x : Fin m → ℂ) :
    (∫ u, kernelConfigurationDeterminant (ellipticProjectionKernel N c) (Fin.cons u x)
      ∂ellipticParticleReference N c) =
      (((N : ℕ) : ℂ) - (m : ℂ)) * kernelConfigurationDeterminant (ellipticProjectionKernel N c) x :=
  integral_kernelConfigurationDeterminant_cons (ellipticParticleReference N c)
    (ellipticProjectionKernel N c) (N : ℕ)
    (integrable_ellipticProjectionKernel_diagonal N c)
    (integral_ellipticProjectionKernel_diagonal N c hc)
    (fun z w => integrable_ellipticProjectionKernel_mul N c z w)
    (fun z w => integral_ellipticProjectionKernel_mul N c hc z w) x

end HeatFlow
