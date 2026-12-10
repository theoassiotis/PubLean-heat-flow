module

public import OV.MatrixClassification
public import OV.OrbitalRootMap
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # The deterministic principal-corner/weighted-deletion identity -/

@[expose] public section

open Matrix MeasureTheory Finset Polynomial

namespace OV.MatrixModel

theorem adjugate_unitary {N : ℕ} (U : UnitaryMatrix N) :
    Matrix.adjugate (U : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.det (U : Matrix (Fin N) (Fin N) ℂ) • star (U : Matrix (Fin N) (Fin N) ℂ) := by
  have hU : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  calc
    _ = (Matrix.adjugate (U : Matrix (Fin N) (Fin N) ℂ) * U) *
        star (U : Matrix (Fin N) (Fin N) ℂ) := by rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    _ = _ := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

theorem adjugate_conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.adjugate ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) =
      (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.adjugate A * star (U : Matrix (Fin N) (Fin N) ℂ) := by
  have hd := congrArg Matrix.det (Unitary.coe_mul_star_self U)
  simp only [Matrix.det_mul, Matrix.det_one, Unitary.coe_star] at hd
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  have hs := adjugate_unitary (star U)
  simp only [Unitary.coe_star, star_star] at hs
  rw [hs, adjugate_unitary U]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd, one_smul, Matrix.mul_assoc]

noncomputable def rowWeights {N : ℕ} (U : UnitaryMatrix (N + 1)) (i : Fin (N + 1)) :
    Orbital.Weights N := by
  refine ⟨(fun j => ‖(U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i j‖ ^ 2),
    (fun _ => sq_nonneg _), ?_⟩
  have he := congrArg (fun A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ => A i i)
    (Unitary.coe_mul_star_self U)
  simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
    Complex.mul_conj, Matrix.one_apply_eq] at he
  have hh := congrArg Complex.re he
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] using hh

theorem scalar_sub_conjugate_diagonal {N : ℕ} (U : UnitaryMatrix N) (x : Tuple N) (t : ℂ) :
    Matrix.scalar (Fin N) t - (conjugate U (diagonal x)).val =
      (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun j => t - (x.x j : ℂ)) *
        star (U : Matrix (Fin N) (Fin N) ℂ) := by
  have hU : (U : Matrix (Fin N) (Fin N) ℂ) * star (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  have hd : Matrix.diagonal (fun j => t - (x.x j : ℂ)) =
      t • (1 : Matrix (Fin N) (Fin N) ℂ) - (diagonal x).val := by
    ext i j
    by_cases h : i = j <;> simp [h, diagonal]
  rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hU]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.scalar]

theorem det_principal_minor_eq_adjugate {N : ℕ} (A : Hermitian (N + 1)) (t : ℂ) :
    Matrix.det (Matrix.scalar (Fin N) t - (restrict (Nat.le_succ N) A).val) =
      Matrix.adjugate (Matrix.scalar (Fin (N + 1)) t - A.val) (Fin.last N) (Fin.last N) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]
  have hcast : Fin.castLE (Nat.le_succ N) = (Fin.castSucc : Fin N → Fin (N + 1)) := rfl
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Fin.succAbove_last,
    restrict, hcast, Matrix.scalar_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp
  · have hc : (i.castSucc : Fin (N + 1)) ≠ j.castSucc := fun he => h (Fin.castSucc_injective N he)
    simp [h, hc]

theorem conjugate_diagonal_entry {N : ℕ} (U : UnitaryMatrix N) (d : Fin N → ℂ) (i : Fin N) :
    ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
      star (U : Matrix (Fin N) (Fin N) ℂ)) i i =
        ∑ j, (‖(U : Matrix (Fin N) (Fin N) ℂ) i j‖ ^ 2 : ℝ) * d j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (U : Matrix (Fin N) (Fin N) ℂ) i j * d j *
      starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) i j) =
      ((U : Matrix (Fin N) (Fin N) ℂ) i j *
        starRingEnd ℂ ((U : Matrix (Fin N) (Fin N) ℂ) i j)) * d j by ring,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- A principal compression has exactly the weighted-delete characteristic
polynomial, with weights given by the squared moduli of the last unitary row. -/
theorem compression_charpoly_eval {N : ℕ} (x : Tuple (N + 1))
    (U : UnitaryMatrix (N + 1)) (t : ℝ) :
    (restrict (Nat.le_succ N) (conjugate U (diagonal x))).val.charpoly.eval (t : ℂ) =
      (((Orbital.weightedDeletePolynomial x (rowWeights U (Fin.last N)).val).eval t : ℝ) : ℂ) := by
  classical
  rw [Matrix.eval_charpoly, det_principal_minor_eq_adjugate, scalar_sub_conjugate_diagonal,
    adjugate_conjugate, Matrix.adjugate_diagonal, conjugate_diagonal_entry]
  simp only [Orbital.weightedDeletePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Orbital.deletePolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_sub, rowWeights]

theorem eigenvalues_compression {N : ℕ} (x : Tuple (N + 1))
    (U : UnitaryMatrix (N + 1)) :
    eigenvalues (restrict (Nat.le_succ N) (conjugate U (diagonal x))) =
      Orbital.interlacingRoots x (rowWeights U (Fin.last N)) := by
  apply Orbital.rootPolynomial_injective N
  apply Polynomial.funext
  intro t
  apply Complex.ofReal_injective
  rw [← charpoly_eval_eigenvalues, compression_charpoly_eval,
    (Orbital.interlacingRoots_spec x (rowWeights U (Fin.last N))).2]

/-- Cauchy interlacing, including every repeated eigenvalue, from the same
weighted-delete identity that defines the orbital link. -/
theorem eigenvalues_interlace {N : ℕ} (A : Hermitian (N + 1)) :
    Interlaces (eigenvalues (restrict (Nat.le_succ N) A)) (eigenvalues A) := by
  obtain ⟨U, hU⟩ := (eigenvalues_eq_iff_conjugate (diagonal (eigenvalues A)) A).mp
    (eigenvalues_diagonal _)
  rw [← hU, eigenvalues_conjugate, eigenvalues_diagonal, eigenvalues_compression]
  exact (Orbital.interlacingRoots_spec _ _).1

end OV.MatrixModel
