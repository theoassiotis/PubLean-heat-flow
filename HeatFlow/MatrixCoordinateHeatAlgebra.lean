module

public import HeatFlow.MatrixHeatOperator
public import HeatFlow.EllipticGaussianCoordinates

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Formal coordinate chain rules for the exact elliptic matrix reassembly. -/

@[expose] public section
noncomputable section

open MvPolynomial Finset

namespace HeatFlow.MatrixCoordinateHeatAlgebra

/-- A two-term chain rule, with the generator identity explicit. -/
theorem pderiv_aeval_two {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ → MvPolynomial τ ℂ) (x : τ) (a b : σ) (r s : ℂ)
    (hf : ∀ j, pderiv x (f j) = C r * aeval f (pderiv a (X j : MvPolynomial σ ℂ)) +
      C s * aeval f (pderiv b (X j : MvPolynomial σ ℂ))) (p : MvPolynomial σ ℂ) :
    pderiv x (aeval f p) = C r * aeval f (pderiv a p) + C s * aeval f (pderiv b p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    simp only [map_mul, pderiv_mul, aeval_X, map_add, hp, hf]
    ring

abbrev CoordinateVariable (N : Size) := Option (EllipticCoordinateIndex N)

/-- Formal elliptic reassembly, retaining the spectral variable. -/
def coordinateGenerator (N : Size) : CoordinateVariable N → MvPolynomial (CoordinateVariable N) ℂ
  | none => X none
  | some (i,j) => C (ellipticCoordinateAlpha N i j) * X (some (i,j)) +
      C (ellipticCoordinateBeta N i j) * X (some (j,i))

def coordinatePullback (N : Size) :
    MvPolynomial (CoordinateVariable N) ℂ →ₐ[ℂ] MvPolynomial (CoordinateVariable N) ℂ :=
  aeval (coordinateGenerator N)

/-- The coefficient of each independent coordinate's pseudocovariance. -/
def coordinateSign (N : Size) (i j : Fin (N : ℕ)) : ℂ := if i ≤ j then 1 else -1

theorem pderiv_coordinateGenerator (N : Size) (i j : Fin (N : ℕ)) (x : CoordinateVariable N) :
    pderiv (some (i,j)) (coordinateGenerator N x) =
      C (ellipticCoordinateAlpha N i j) * coordinatePullback N (pderiv (some (i,j)) (X x)) +
      C (ellipticCoordinateBeta N j i) * coordinatePullback N (pderiv (some (j,i)) (X x)) := by
  rcases x with _ | ⟨k,l⟩
  · simp [coordinateGenerator, coordinatePullback]
  · by_cases hik : i = k <;> by_cases hjl : j = l <;>
      by_cases hil : i = l <;> by_cases hjk : j = k <;>
      simp_all [coordinateGenerator, coordinatePullback,
        ellipticCoordinateAlpha, ellipticCoordinateBeta, eq_comm]

theorem pderiv_coordinatePullback (N : Size) (i j : Fin (N : ℕ))
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    pderiv (some (i,j)) (coordinatePullback N p) =
      C (ellipticCoordinateAlpha N i j) * coordinatePullback N (pderiv (some (i,j)) p) +
      C (ellipticCoordinateBeta N j i) * coordinatePullback N (pderiv (some (j,i)) p) :=
  pderiv_aeval_two (coordinateGenerator N) _ _ _ _ _ (pderiv_coordinateGenerator N i j) p

theorem pderiv_twice_coordinatePullback (N : Size) (i j : Fin (N : ℕ))
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    pderiv (some (i,j)) (pderiv (some (i,j)) (coordinatePullback N p)) =
      C (ellipticCoordinateAlpha N i j) ^ 2 *
        coordinatePullback N (pderiv (some (i,j)) (pderiv (some (i,j)) p)) +
      2 * C (ellipticCoordinateAlpha N i j) * C (ellipticCoordinateBeta N j i) *
        coordinatePullback N (pderiv (some (i,j)) (pderiv (some (j,i)) p)) +
      C (ellipticCoordinateBeta N j i) ^ 2 *
        coordinatePullback N (pderiv (some (j,i)) (pderiv (some (j,i)) p)) := by
  simp only [pderiv_coordinatePullback, map_add, pderiv_C_mul]
  rw [pderiv_comm (some (j,i)) (some (i,j)) p]
  ring

/-- Each transposed coordinate pair recovers exactly twice the entry contraction. -/
theorem coordinate_hessian_pair (N : Size) (i j : Fin (N : ℕ))
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    C (coordinateSign N i j) *
        pderiv (some (i,j)) (pderiv (some (i,j)) (coordinatePullback N p)) +
      C (coordinateSign N j i) *
        pderiv (some (j,i)) (pderiv (some (j,i)) (coordinatePullback N p)) =
      2 * coordinatePullback N (pderiv (some (i,j)) (pderiv (some (j,i)) p)) := by
  rw [pderiv_twice_coordinatePullback, pderiv_twice_coordinatePullback,
    pderiv_comm (some (j,i)) (some (i,j)) p]
  have hc : 2 * (C ellipticCoordinateScale : MvPolynomial (CoordinateVariable N) ℂ) ^ 2 = 1 := by
    rw [← map_pow, show (2 : MvPolynomial (CoordinateVariable N) ℂ) = C (2 : ℂ) by exact (map_ofNat C 2).symm,
      ← map_mul, ellipticCoordinateScale_sq]
    norm_num
  rcases lt_trichotomy i j with hij | hij | hji
  · simp only [coordinateSign, ellipticCoordinateAlpha, ellipticCoordinateBeta,
      ne_of_lt hij, ne_of_gt hij, hij, not_lt_of_gt hij, le_of_lt hij,
      not_le_of_gt hij, ↓reduceIte, map_one, map_neg]
    linear_combination 2 * coordinatePullback N (pderiv (some (i,j)) (pderiv (some (j,i)) p)) * hc
  · subst j
    simp [coordinateSign, ellipticCoordinateAlpha, ellipticCoordinateBeta]
    ring
  · simp only [coordinateSign, ellipticCoordinateAlpha, ellipticCoordinateBeta,
      ne_of_lt hji, ne_of_gt hji, hji, not_lt_of_gt hji, le_of_lt hji,
      not_le_of_gt hji, ↓reduceIte, map_one, map_neg]
    linear_combination 2 * coordinatePullback N (pderiv (some (i,j)) (pderiv (some (j,i)) p)) * hc

/-- The signed diagonal coordinate Hessian determined by the source pseudocovariances. -/
def coordinateLaplacian (N : Size) :
    Module.End ℂ (MvPolynomial (CoordinateVariable N) ℂ) :=
  ∑ i : Fin (N : ℕ), ∑ j : Fin (N : ℕ), coordinateSign N i j •
    ((pderiv (some (i,j))).toLinearMap.comp (pderiv (some (i,j))).toLinearMap)

@[simp]
theorem coordinateLaplacian_apply (N : Size) (p : MvPolynomial (CoordinateVariable N) ℂ) :
    coordinateLaplacian N p = ∑ i : Fin (N : ℕ), ∑ j : Fin (N : ℕ),
      C (coordinateSign N i j) * pderiv (some (i,j)) (pderiv (some (i,j)) p) := by
  simp [coordinateLaplacian, MvPolynomial.smul_eq_C_mul]

/-- Signed coordinate contraction intertwines the exact entry contraction on every polynomial. -/
theorem coordinateLaplacian_pullback (N : Size) (p : MvPolynomial (CoordinateVariable N) ℂ) :
    coordinateLaplacian N (coordinatePullback N p) =
      coordinatePullback N (MatrixHeatAlgebra.entryLaplacian p) := by
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun (i : Fin (N : ℕ)) _ => Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun (j : Fin (N : ℕ)) _ => coordinate_hessian_pair N i j p))
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun i j : Fin (N : ℕ) =>
    C (coordinateSign N j i) * pderiv (some (j,i)) (pderiv (some (j,i)) (coordinatePullback N p)))] at hsum
  have htarget : 2 * coordinateLaplacian N (coordinatePullback N p) =
      2 * coordinatePullback N (MatrixHeatAlgebra.entryLaplacian p) := by
    simpa only [coordinateLaplacian_apply, MatrixHeatAlgebra.entryLaplacian_apply,
      map_sum, ← Finset.mul_sum, ← two_mul] using hsum
  exact mul_left_cancel₀ (by exact_mod_cast (two_ne_zero : (2 : ℂ) ≠ 0)) htarget

/-- Reassembly leaves differentiation in the spectral variable unchanged. -/
theorem pderiv_spectral_coordinatePullback (N : Size)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    pderiv none (coordinatePullback N p) = coordinatePullback N (pderiv none p) := by
  have hf (x : CoordinateVariable N) : pderiv none (coordinateGenerator N x) =
      C (1 : ℂ) * aeval (coordinateGenerator N) (pderiv none (X x : MvPolynomial (CoordinateVariable N) ℂ)) +
      C (0 : ℂ) * aeval (coordinateGenerator N) (pderiv none (X x : MvPolynomial (CoordinateVariable N) ℂ)) := by
    cases x <;> simp [coordinateGenerator]
  simpa only [coordinatePullback, map_one, map_zero, one_mul, zero_mul, add_zero] using
    pderiv_aeval_two (coordinateGenerator N) none none none 1 0 hf p

theorem coordinateLaplacian_pow_pullback (N : Size) (k : ℕ)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    (coordinateLaplacian N ^ k) (coordinatePullback N p) =
      coordinatePullback N ((MatrixHeatAlgebra.entryLaplacian ^ k) p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp, ih, coordinateLaplacian_pullback]

theorem spectralDerivative_pow_coordinatePullback (N : Size) (k : ℕ)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    (MatrixHeatAlgebra.spectralDerivative ^ k) (coordinatePullback N p) =
      coordinatePullback N ((MatrixHeatAlgebra.spectralDerivative ^ k) p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp, ih, MatrixHeatAlgebra.spectralDerivative_apply,
      pderiv_spectral_coordinatePullback]

/-- The determinant's signed coordinate Hessian is minus its second spectral derivative. -/
theorem coordinateLaplacian_characteristic (N : Size) :
    coordinateLaplacian N (coordinatePullback N (MatrixHeatAlgebra.characteristic (R := ℂ) (Fin (N : ℕ)))) =
      -(MatrixHeatAlgebra.spectralDerivative ^ 2)
        (coordinatePullback N (MatrixHeatAlgebra.characteristic (R := ℂ) (Fin (N : ℕ)))) := by
  rw [coordinateLaplacian_pullback, MatrixHeatAlgebra.entryLaplacian_characteristic,
    map_neg, spectralDerivative_pow_coordinatePullback]

/-- All repeated contractions transfer, with no hidden cutoff convention. -/
theorem coordinateLaplacian_pow_characteristic (N : Size) (k : ℕ) :
    (coordinateLaplacian N ^ k)
        (coordinatePullback N (MatrixHeatAlgebra.characteristic (R := ℂ) (Fin (N : ℕ)))) =
      (-1 : ℂ) ^ k • (MatrixHeatAlgebra.spectralDerivative ^ (2 * k))
        (coordinatePullback N (MatrixHeatAlgebra.characteristic (R := ℂ) (Fin (N : ℕ)))) := by
  rw [coordinateLaplacian_pow_pullback, MatrixHeatAlgebra.entryLaplacian_pow_characteristic,
    map_smul, spectralDerivative_pow_coordinatePullback]

/-- A finite exponential of the signed coordinate Laplacian, with arbitrary explicit cutoff. -/
def coordinateHeatSum (N : Size) (cutoff : ℕ) (a : ℂ)
    (p : MvPolynomial (CoordinateVariable N) ℂ) : MvPolynomial (CoordinateVariable N) ℂ :=
  ∑ k ∈ Finset.range cutoff, (a ^ k / (k.factorial : ℂ)) • (coordinateLaplacian N ^ k) p

theorem coordinateHeatSum_characteristic (N : Size) (cutoff : ℕ) (a : ℂ) :
    coordinateHeatSum N cutoff a
        (coordinatePullback N (MatrixHeatAlgebra.characteristic (R := ℂ) (Fin (N : ℕ)))) =
      MatrixHeatAlgebra.spectralHeatSum cutoff (-a)
        (coordinatePullback N (MatrixHeatAlgebra.characteristic (R := ℂ) (Fin (N : ℕ)))) := by
  simp only [coordinateHeatSum, MatrixHeatAlgebra.spectralHeatSum,
    MatrixHeatAlgebra.spectralOperatorSum, coordinateLaplacian_pow_characteristic]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, neg_pow]
  congr 1
  simp only [div_eq_mul_inv]
  ring

/-- Evaluation of the universal characteristic polynomial is the literal matrix charpoly. -/
theorem aeval_characteristic (N : Size) (z : ℂ) (B : Mat N) :
    aeval (fun x : CoordinateVariable N => x.elim z (fun ij => B ij.1 ij.2))
      (MatrixHeatAlgebra.characteristic (R := ℂ) (Fin (N : ℕ))) = B.charpoly.eval z := by
  rw [MatrixHeatAlgebra.characteristic, AlgHom.map_det, Matrix.eval_charpoly]
  congr 1
  ext i j
  by_cases hij : i = j <;>
    simp [MatrixHeatAlgebra.pencil, Matrix.scalar, Matrix.map_apply, hij]

/-- Evaluation of the formal coordinate pullback gives the actual reassembled determinant. -/
theorem aeval_coordinatePullback_characteristic (N : Size) (z : ℂ)
    (y : EllipticCoordinateSpace N) :
    aeval (fun x : CoordinateVariable N => x.elim z y)
      (coordinatePullback N (MatrixHeatAlgebra.characteristic (R := ℂ) (Fin (N : ℕ)))) =
      (ellipticCoordinateReassembly N y).charpoly.eval z := by
  rw [coordinatePullback, MvPolynomial.comp_aeval_apply]
  have he : (fun x => aeval (fun x : CoordinateVariable N => x.elim z y) (coordinateGenerator N x)) =
      (fun x : CoordinateVariable N => x.elim z (fun ij => ellipticCoordinateReassembly N y ij.1 ij.2)) := by
    funext x
    cases x with
    | none => simp [coordinateGenerator]
    | some ij => rcases ij with ⟨i,j⟩; simp [coordinateGenerator, ellipticCoordinateReassembly_apply]
  rw [he, aeval_characteristic]

end HeatFlow.MatrixCoordinateHeatAlgebra
