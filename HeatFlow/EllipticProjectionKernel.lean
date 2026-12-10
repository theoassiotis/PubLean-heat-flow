module

public import HeatFlow.EllipticPolynomialEnsembleDensity
public import HeatFlow.OrthogonalProjectionKernel

@[expose] public section
noncomputable section

open MeasureTheory Finset Polynomial

namespace HeatFlow

/-- The rank-N polynomial projection kernel relative to the scalar elliptic reference measure. -/
def ellipticProjectionKernel (N : Size) (c z w : ℂ) : ℂ :=
  orthogonalProjectionKernel (fun k : Fin (N : ℕ) => (heatHermite N c k).eval)
    (fun k : Fin (N : ℕ) => (ellipticHermiteNormSq N k : ℂ)) z w

/-- Kernel matrix at a complete N-particle configuration. -/
def ellipticProjectionKernelMatrix (N : Size) (c : ℂ) (z : Fin (N : ℕ) → ℂ) : Mat N :=
  Matrix.of fun i j => ellipticProjectionKernel N c (z i) (z j)

/-- The pointwise kernel determinant is the squared Vandermonde divided by all basis norms. -/
theorem det_ellipticProjectionKernelMatrix (N : Size) (c : ℂ) (z : Fin (N : ℕ) → ℂ) :
    (ellipticProjectionKernelMatrix N c z).det =
      ((‖(Matrix.vandermonde z).det‖ ^ 2 : ℝ) : ℂ) /
        ∏ k : Fin (N : ℕ), (ellipticHermiteNormSq N k : ℂ) := by
  change (Matrix.of (fun i j : Fin (N : ℕ) =>
    orthogonalProjectionKernel (fun k : Fin (N : ℕ) => (heatHermite N c k).eval)
      (fun k : Fin (N : ℕ) => (ellipticHermiteNormSq N k : ℂ)) (z i) (z j))).det = _
  rw [det_orthogonalProjectionKernel_matrix, det_heatHermite_evaluation_eq_vandermonde]
  simp [Complex.mul_conj']

/-- The normalized N-particle joint density is exactly `det(K)/N!`, pointwise. -/
theorem ellipticEnsembleDensity_eq_det_kernel (N : Size) (c : ℂ) (z : Fin (N : ℕ) → ℂ) :
    (ellipticEnsembleDensity N z : ℂ) =
      (ellipticProjectionKernelMatrix N c z).det / ((N : ℕ).factorial : ℂ) := by
  rw [det_ellipticProjectionKernelMatrix]
  simp only [ellipticEnsembleDensity, ellipticEnsembleNormalization, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_prod]
  ring

/-- Real density form used by the actual probability measure. -/
theorem ellipticEnsembleDensity_eq_re_det_kernel (N : Size) (c : ℂ) (z : Fin (N : ℕ) → ℂ) :
    ellipticEnsembleDensity N z =
      (ellipticProjectionKernelMatrix N c z).det.re / ((N : ℕ).factorial : ℝ) := by
  have h := congrArg Complex.re (ellipticEnsembleDensity_eq_det_kernel N c z)
  simpa only [Complex.ofReal_re, Complex.div_natCast_re] using h

/-- Exact determinantal density of the constructed ensemble relative to its scalar-product reference. -/
theorem ellipticPolynomialEnsemble_eq_withDensity_kernel (N : Size) (c : ℂ) :
    ellipticPolynomialEnsemble N c = (ellipticParticleProduct N c).withDensity
      (fun z => ENNReal.ofReal ((ellipticProjectionKernelMatrix N c z).det.re /
        ((N : ℕ).factorial : ℝ))) := by
  unfold ellipticPolynomialEnsemble
  simp_rw [ellipticEnsembleDensity_eq_re_det_kernel N c]

/-- The exact polynomial kernel, in the conventional coefficient form of Lemma 3.1. -/
theorem ellipticProjectionKernel_eq_sum (N : Size) (c z w : ℂ) :
    ellipticProjectionKernel N c z w =
      ∑ k : Fin (N : ℕ), ((N : ℕ) : ℂ) ^ (k : ℕ) / (k.val.factorial : ℂ) *
        ((heatHermite N c k).eval z * star ((heatHermite N c k).eval w)) := by
  unfold ellipticProjectionKernel orthogonalProjectionKernel
  apply Finset.sum_congr rfl
  intro k hk
  simp only [ellipticHermiteNormSq, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Kernel products are integrable under the genuine scalar reference probability. -/
theorem integrable_ellipticProjectionKernel_mul (N : Size) (c z w : ℂ) :
    Integrable (fun u => ellipticProjectionKernel N c z u * ellipticProjectionKernel N c u w)
      (ellipticParticleReference N c) :=
  integrable_orthogonalProjectionKernel_mul _ _ _
    (fun _k _l => integrable_ellipticScalarGaussian_polynomial_mul_star _ _ _ _) z w

/-- The actual scalar product reproduces the polynomial projection kernel. -/
theorem integral_ellipticProjectionKernel_mul (N : Size) (c : ℂ) (hc : ‖c‖ < 1) (z w : ℂ) :
    (∫ u, ellipticProjectionKernel N c z u * ellipticProjectionKernel N c u w
      ∂ellipticParticleReference N c) = ellipticProjectionKernel N c z w := by
  apply integral_orthogonalProjectionKernel_mul
  · intro k
    exact_mod_cast (ellipticHermiteNormSq_pos N k).ne'
  · intro k l
    exact integrable_ellipticScalarGaussian_polynomial_mul_star _ _ _ _
  · intro k l
    simpa only [Fin.val_inj] using integral_ellipticParticleReference_heatHermite N c hc k l

/-- The kernel has trace N under its actual scalar reference measure. -/
theorem integral_ellipticProjectionKernel_diagonal (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    (∫ u, ellipticProjectionKernel N c u u ∂ellipticParticleReference N c) = ((N : ℕ) : ℂ) := by
  have h := integral_orthogonalProjectionKernel_diagonal (ellipticParticleReference N c)
    (fun k : Fin (N : ℕ) => (heatHermite N c k).eval)
    (fun k : Fin (N : ℕ) => (ellipticHermiteNormSq N k : ℂ))
    (fun k => by exact_mod_cast (ellipticHermiteNormSq_pos N k).ne')
    (fun k l => integrable_ellipticScalarGaussian_polynomial_mul_star _ _ _ _)
    (fun k l => by simpa only [Fin.val_inj] using integral_ellipticParticleReference_heatHermite N c hc k l)
  simpa only [ellipticProjectionKernel, Fintype.card_fin] using h

end HeatFlow
