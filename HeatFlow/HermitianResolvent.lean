module

public import HeatFlow.Definitions
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator

namespace HeatFlow

/-- The matrix resolvent with the paper's convention `zI-A`. -/
def matrixResolvent (N : Size) (z : ℂ) (A : Mat N) : Mat N :=
  Ring.inverse (algebraMap ℂ (Mat N) z - A)

/-- A Hermitian matrix has an invertible spectral shift throughout the upper half-plane. -/
theorem isUnit_shift_of_isHermitian (N : Size) (A : Mat N) (hA : A.IsHermitian)
    (z : ℂ) (hz : 0 < z.im) : IsUnit (algebraMap ℂ (Mat N) z - A) := by
  change z ∈ resolventSet ℂ A
  rw [← Set.notMem_compl_iff]
  change z ∉ spectrum ℂ A
  rw [hA.spectrum_eq_image_range]
  rintro ⟨x, _, rfl⟩
  simp at hz

/-- The actual matrix inverse diagonalizes in the Hermitian eigenbasis. -/
theorem matrixResolvent_eq_conj_diagonal (N : Size) (A : Mat N) (hA : A.IsHermitian)
    (z : ℂ) (hz : 0 < z.im) :
    matrixResolvent N z A = (Unitary.conjStarAlgAut ℂ (Mat N) hA.eigenvectorUnitary)
      (Matrix.diagonal (fun i => (z - (hA.eigenvalues i : ℂ))⁻¹)) := by
  let U := hA.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ (Mat N) U
  let d (i : Fin (N : ℕ)) := z - (hA.eigenvalues i : ℂ)
  have hs : algebraMap ℂ (Mat N) z - A = e (Matrix.diagonal d) := by
    rw [show Matrix.diagonal d =
        algebraMap ℂ (Mat N) z - Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) by
      rw [Matrix.algebraMap_eq_diagonal, ← Matrix.diagonal_sub]
      rfl]
    rw [map_sub, AlgHomClass.commutes e]
    congr 1
    exact hA.spectral_theorem
  have hd0 (i : Fin (N : ℕ)) : d i ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    simp only [d, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at h'
    exact hz.ne' h'
  have hdU : IsUnit d := by
    refine isUnit_iff_exists.mpr ⟨fun i => (d i)⁻¹, ?_, ?_⟩
    · funext i
      exact mul_inv_cancel₀ (hd0 i)
    · funext i
      exact inv_mul_cancel₀ (hd0 i)
  have hdinv : Ring.inverse d = fun i => (d i)⁻¹ := by
    funext i
    exact (hdU.map_ringInverse (Pi.evalRingHom (fun _ : Fin (N : ℕ) => ℂ) i)).trans
      (Ring.inverse_eq_inv _)
  change matrixResolvent N z A = e (Matrix.diagonal (fun i => (d i)⁻¹))
  unfold matrixResolvent
  rw [hs, ← map_ringInverse, ← Matrix.nonsing_inv_eq_ringInverse, Matrix.inv_diagonal, hdinv]

/-- The actual Euclidean operator norm of the Hermitian resolvent is at most
the reciprocal imaginary part. -/
theorem operatorNorm_matrixResolvent_le (N : Size) (A : Mat N) (hA : A.IsHermitian)
    (z : ℂ) (hz : 0 < z.im) :
    operatorNorm N (matrixResolvent N z A) ≤ z.im⁻¹ := by
  rw [operatorNorm, Matrix.l2_opNorm_toEuclideanCLM, matrixResolvent_eq_conj_diagonal N A hA z hz]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hz.le)).2
  intro i
  rw [norm_inv]
  apply inv_anti₀ hz
  have h := Complex.abs_im_le_norm (z - (hA.eigenvalues i : ℂ))
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hz] using h

/-- Every real eigenvalue contributes once with its algebraic multiplicity
to the trace of the Hermitian resolvent. -/
theorem trace_matrixResolvent_eq_sum (N : Size) (A : Mat N) (hA : A.IsHermitian)
    (z : ℂ) (hz : 0 < z.im) :
    Matrix.trace (matrixResolvent N z A) =
      ∑ i : Fin (N : ℕ), (z - (hA.eigenvalues i : ℂ))⁻¹ := by
  rw [matrixResolvent_eq_conj_diagonal N A hA z hz, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]

/-- The upper-half-plane resolvent is differentiable in the matrix variable
with derivative `B ↦ G B G` in the Euclidean operator norm. -/
theorem hasFDerivAt_matrixResolvent (N : Size) (z : ℂ) (A : Mat N)
    (hA : A.IsHermitian) (hz : 0 < z.im) :
    HasFDerivAt (matrixResolvent N z)
      (ContinuousLinearMap.mulLeftRight ℂ (Mat N) (matrixResolvent N z A) (matrixResolvent N z A))
      A := by
  obtain ⟨u, hu⟩ := isUnit_shift_of_isHermitian N A hA z hz
  have hi : (↑u⁻¹ : Mat N) = matrixResolvent N z A := by
    rw [matrixResolvent, ← hu, Ring.inverse_unit]
  have hInv := hasFDerivAt_ringInverse (𝕜 := ℂ) u
  rw [hi, hu] at hInv
  have hShift : HasFDerivAt (fun B : Mat N => algebraMap ℂ (Mat N) z - B)
      (-(ContinuousLinearMap.id ℂ (Mat N))) A := (hasFDerivAt_id A).const_sub _
  let L := ContinuousLinearMap.mulLeftRight ℂ (Mat N) (matrixResolvent N z A) (matrixResolvent N z A)
  have h := hInv.comp A hShift
  change HasFDerivAt (matrixResolvent N z) ((-L).comp (-(ContinuousLinearMap.id ℂ (Mat N)))) A at h
  have hL : (-L).comp (-(ContinuousLinearMap.id ℂ (Mat N))) = L := by
    ext B : 1
    simp
  rwa [hL] at h

end HeatFlow
