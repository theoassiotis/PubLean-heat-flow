module

public import OV.ArrowMatrixDeterminant

/-! # The characteristic polynomial and spectrum of a diagonal Hermitian border -/

@[expose] public section

open Matrix Polynomial Finset

namespace OV.MatrixModel

open OV.Orbital

theorem charmatrix_border_diagonal {N : ℕ} (x : Tuple N) (v : Fin N → ℂ) (t : ℝ) :
    (borderHermitian (diagonal x) v t).val.charmatrix =
      arrowMatrix (fun i => (X : ℂ[X]) - C (x.x i : ℂ)) (fun i => -C (v i))
        (fun i => -C (star (v i))) (X - C (t : ℂ)) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.charmatrix_apply_eq, arrowMatrix]
    | cast j =>
      have hne : Fin.last N ≠ j.castSucc := by intro h; have := congrArg Fin.val h; simp at this; omega
      simp [Matrix.charmatrix_apply_ne _ _ _ hne, arrowMatrix]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp [arrowMatrix]
    | cast j =>
      by_cases hij : i = j
      · subst j
        simp [Matrix.charmatrix_apply_eq, diagonal, arrowMatrix]
      · simp [diagonal, arrowMatrix, hij]

theorem charpoly_border_diagonal {N : ℕ} (x : Tuple N) (v : Fin N → ℂ) (t : ℝ) :
    (borderHermitian (diagonal x) v t).val.charpoly =
      (borderedPolynomial x (fun i => Complex.normSq (v i)) t).map (algebraMap ℝ ℂ) := by
  rw [Matrix.charpoly, charmatrix_border_diagonal,
    det_arrowMatrix_domain _ _ _ _ (fun i => Polynomial.X_sub_C_ne_zero _)]
  have hc (i : Fin N) : (-C (star (v i))) * (-C (v i)) = C (Complex.normSq (v i) : ℂ) := by
    rw [neg_mul_neg, ← Polynomial.C_mul]
    congr 1
    simpa [mul_comm] using Complex.mul_conj (v i)
  simp_rw [hc]
  change _ = (Polynomial.mapRingHom (algebraMap ℝ ℂ)) (borderedPolynomial x (fun i => Complex.normSq (v i)) t)
  simp only [borderedPolynomial, residuePolynomial, rootPolynomial, coordinateDeletePolynomial,
    map_sub, map_mul, map_sum, map_prod, Polynomial.coe_mapRingHom,
    Polynomial.map_X, Polynomial.map_C]
  rfl

/-- Positive residues identify the full ordered spectrum, with no assumed
matrix spectral formula or eigenvalue density. -/
theorem eigenvalues_border_diagonal {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (v : Fin N → ℂ) (hv : ∀ i, v i ≠ 0) (t : ℝ) :
    eigenvalues (borderHermitian (diagonal x) v t) =
      borderedRoots x hx (fun i => Complex.normSq (v i))
        (fun i => Complex.normSq_pos.mpr (hv i)) t := by
  let y := borderedRoots x hx (fun i => Complex.normSq (v i)) (fun i => Complex.normSq_pos.mpr (hv i)) t
  apply Orbital.rootPolynomial_injective (N + 1)
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [← (borderedRoots_spec x hx _ (fun i => Complex.normSq_pos.mpr (hv i)) t).2]
  rw [← charpoly_border_diagonal]
  change (Polynomial.mapRingHom (algebraMap ℝ ℂ)) (rootPolynomial (eigenvalues (borderHermitian (diagonal x) v t))) = _
  simp only [rootPolynomial, map_prod, map_sub, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C]
  exact (charpoly_eq _).symm

end OV.MatrixModel
