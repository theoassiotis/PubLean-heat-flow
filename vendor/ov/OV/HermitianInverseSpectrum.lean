module

public import OV.ScaledReciprocalChart

/-! # Ordered spectrum of the scaled inverse, including repeated roots -/

@[expose] public section

open Matrix MeasureTheory Set Finset Polynomial
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital

theorem scaledInverse_diagonal {N : ℕ} (x : Tuple N) (hx : ∀ i, 0 < x.x i) :
    scaledInverse (diagonal x) = rawDiagonal (fun i => 2 / x.x i) := by
  have hi : (Matrix.diagonal (fun i => (x.x i : ℂ)))⁻¹ =
      Matrix.diagonal (fun i => (x.x i : ℂ)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Complex.ofReal_ne_zero.mpr (hx i).ne']
    · simp [hij]
  apply Subtype.ext
  change (2 : ℂ) • (Matrix.diagonal (fun i => (x.x i : ℂ)))⁻¹ =
    Matrix.diagonal (fun i => ((2 / x.x i : ℝ) : ℂ))
  rw [hi]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [div_eq_mul_inv]
  · simp [hij]

theorem eigenvalues_scaledInverse_diagonal {N : ℕ} (x : Tuple N) (hx : ∀ i, 0 < x.x i) :
    eigenvalues (scaledInverse (diagonal x)) = scaledReciprocalTuple x hx := by
  calc
    _ = eigenvalues (diagonal (scaledReciprocalTuple x hx)) := by
      apply eigenvalues_eq_of_charpoly_eq
      rw [scaledInverse_diagonal x hx]
      dsimp only [rawDiagonal, diagonal, scaledReciprocalTuple, scaledReciprocalReverse]
      rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
      exact (Equiv.prod_comp Fin.revPerm (fun i : Fin N => (X - C ((2 / x.x i : ℝ) : ℂ)))).symm
    _ = _ := eigenvalues_diagonal _

/-- Positivity is the natural domain restriction for decreasing reciprocal
coordinates. No distinctness hypothesis is required. -/
theorem eigenvalues_scaledInverse {N : ℕ} (A : Hermitian N)
    (hA : ∀ i, 0 < (eigenvalues A).x i) :
    eigenvalues (scaledInverse A) = scaledReciprocalTuple (eigenvalues A) hA := by
  obtain ⟨U,hU⟩ := (eigenvalues_eq_iff_conjugate (diagonal (eigenvalues A)) A).mp (eigenvalues_diagonal _)
  calc
    _ = eigenvalues (scaledInverse (conjugate U (diagonal (eigenvalues A)))) :=
      congrArg (fun B => eigenvalues (scaledInverse B)) hU.symm
    _ = eigenvalues (scaledInverse (diagonal (eigenvalues A))) := by
      rw [scaledInverse_conjugate, eigenvalues_conjugate]
    _ = _ := eigenvalues_scaledInverse_diagonal (eigenvalues A) hA

theorem scaledInverse_positive {N : ℕ} (A : Hermitian N)
    (hA : ∀ i, 0 < (eigenvalues A).x i) : ∀ i, 0 < (eigenvalues (scaledInverse A)).x i := by
  rw [eigenvalues_scaledInverse A hA]
  intro i
  exact div_pos (by norm_num) (hA i.rev)

end OV.MatrixModel
