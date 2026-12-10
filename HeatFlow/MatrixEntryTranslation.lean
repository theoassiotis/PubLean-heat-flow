module

public import HeatFlow.MatrixSpectralSpecialization

import Mathlib.Tactic.Ring

/-! Deterministic entry translation preserves the exact matrix-coordinate heat identities. -/

@[expose] public section
noncomputable section
open MvPolynomial Finset
open HeatFlow.MatrixCoordinateHeatAlgebra

namespace HeatFlow

/-- Translate only matrix entries, retaining the formal spectral variable. -/
def entryTranslationGenerator (N : Size) (A : Mat N) :
    CoordinateVariable N → MvPolynomial (CoordinateVariable N) ℂ
  | none => X none
  | some ij => C (A ij.1 ij.2) + X (some ij)

def entryTranslation (N : Size) (A : Mat N) :
    MvPolynomial (CoordinateVariable N) ℂ →ₐ[ℂ] MvPolynomial (CoordinateVariable N) ℂ :=
  aeval (entryTranslationGenerator N A)

/-- Translation commutes with every entry and spectral partial derivative. -/
theorem pderiv_entryTranslation (N : Size) (A : Mat N) (x : CoordinateVariable N)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    pderiv x (entryTranslation N A p) = entryTranslation N A (pderiv x p) := by
  have hf (u : CoordinateVariable N) : pderiv x (entryTranslationGenerator N A u) =
      C (1 : ℂ) * aeval (entryTranslationGenerator N A) (pderiv x (X u : MvPolynomial (CoordinateVariable N) ℂ)) +
      C (0 : ℂ) * aeval (entryTranslationGenerator N A) (pderiv x (X u : MvPolynomial (CoordinateVariable N) ℂ)) := by
    cases x <;> cases u <;> simp [entryTranslationGenerator, Pi.single_apply]
  simpa only [entryTranslation, map_one, map_zero, one_mul, zero_mul, add_zero] using
    pderiv_aeval_two (entryTranslationGenerator N A) x x x 1 0 hf p

theorem entryLaplacian_entryTranslation (N : Size) (A : Mat N)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    MatrixHeatAlgebra.entryLaplacian (entryTranslation N A p) =
      entryTranslation N A (MatrixHeatAlgebra.entryLaplacian p) := by
  simp only [MatrixHeatAlgebra.entryLaplacian_apply, pderiv_entryTranslation, map_sum]

theorem entryLaplacian_pow_entryTranslation (N : Size) (A : Mat N) (k : ℕ)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    (MatrixHeatAlgebra.entryLaplacian ^ k) (entryTranslation N A p) =
      entryTranslation N A ((MatrixHeatAlgebra.entryLaplacian ^ k) p) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', mul_apply_eq_comp, ih, entryLaplacian_entryTranslation]

theorem spectralDerivative_pow_entryTranslation (N : Size) (A : Mat N) (k : ℕ)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    (MatrixHeatAlgebra.spectralDerivative ^ k) (entryTranslation N A p) =
      entryTranslation N A ((MatrixHeatAlgebra.spectralDerivative ^ k) p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp, ih, MatrixHeatAlgebra.spectralDerivative_apply,
      pderiv_entryTranslation]

/-- The formal determinant after both deterministic translation and elliptic reassembly. -/
def translatedCoordinateCharacteristic (N : Size) (A : Mat N) :
    MvPolynomial (CoordinateVariable N) ℂ :=
  coordinatePullback N (entryTranslation N A (MatrixHeatAlgebra.characteristic (R := ℂ) (Fin (N : ℕ))))

theorem coordinateLaplacian_pow_translatedCharacteristic (N : Size) (A : Mat N) (k : ℕ) :
    (coordinateLaplacian N ^ k) (translatedCoordinateCharacteristic N A) =
      (-1 : ℂ) ^ k • (MatrixHeatAlgebra.spectralDerivative ^ (2 * k))
        (translatedCoordinateCharacteristic N A) := by
  rw [translatedCoordinateCharacteristic, coordinateLaplacian_pow_pullback,
    entryLaplacian_pow_entryTranslation, MatrixHeatAlgebra.entryLaplacian_pow_characteristic,
    map_smul, map_smul, spectralDerivative_pow_coordinatePullback,
    spectralDerivative_pow_entryTranslation]

/-- The translated determinant obeys the same heat sign reversal for every finite cutoff. -/
theorem coordinateHeatSum_translatedCharacteristic (N : Size) (A : Mat N) (cutoff : ℕ) (a : ℂ) :
    coordinateHeatSum N cutoff a (translatedCoordinateCharacteristic N A) =
      MatrixHeatAlgebra.spectralHeatSum cutoff (-a) (translatedCoordinateCharacteristic N A) := by
  simp only [coordinateHeatSum, MatrixHeatAlgebra.spectralHeatSum,
    MatrixHeatAlgebra.spectralOperatorSum, coordinateLaplacian_pow_translatedCharacteristic]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, neg_pow]
  congr 1
  simp only [div_eq_mul_inv]
  ring

/-- Evaluation of an entry translation is evaluation at the translated matrix entries. -/
theorem aeval_entryTranslation (N : Size) (A : Mat N) (z : ℂ)
    (y : EllipticCoordinateSpace N) (p : MvPolynomial (CoordinateVariable N) ℂ) :
    aeval (fun x : CoordinateVariable N => x.elim z y) (entryTranslation N A p) =
      aeval (fun x : CoordinateVariable N => x.elim z (fun ij => A ij.1 ij.2 + y ij)) p := by
  rw [entryTranslation, MvPolynomial.comp_aeval_apply]
  have he : (fun x => aeval (fun u : CoordinateVariable N => u.elim z y)
      (entryTranslationGenerator N A x)) =
      (fun x : CoordinateVariable N => x.elim z (fun ij => A ij.1 ij.2 + y ij)) := by
    funext x
    cases x <;> simp [entryTranslationGenerator]
  rw [he]

/-- Evaluation commutes with formal reassembly on every multivariate polynomial. -/
theorem aeval_coordinatePullback (N : Size) (z : ℂ) (y : EllipticCoordinateSpace N)
    (p : MvPolynomial (CoordinateVariable N) ℂ) :
    aeval (fun x : CoordinateVariable N => x.elim z y) (coordinatePullback N p) =
      aeval (fun x : CoordinateVariable N => x.elim z
        (fun ij => ellipticCoordinateReassembly N y ij.1 ij.2)) p := by
  rw [coordinatePullback, MvPolynomial.comp_aeval_apply]
  have he : (fun x => aeval (fun u : CoordinateVariable N => u.elim z y) (coordinateGenerator N x)) =
      (fun x : CoordinateVariable N => x.elim z
        (fun ij => ellipticCoordinateReassembly N y ij.1 ij.2)) := by
    funext x
    cases x with
    | none => simp [coordinateGenerator]
    | some ij => rcases ij with ⟨i,j⟩; simp [coordinateGenerator, ellipticCoordinateReassembly_apply]
  rw [he]

/-- The translated coordinate determinant is the literal characteristic polynomial
of the deterministic matrix plus the reassembled random matrix. -/
theorem aeval_translatedCoordinateCharacteristic (N : Size) (A : Mat N) (z : ℂ)
    (y : EllipticCoordinateSpace N) :
    aeval (fun x : CoordinateVariable N => x.elim z y) (translatedCoordinateCharacteristic N A) =
      (A + ellipticCoordinateReassembly N y).charpoly.eval z := by
  rw [translatedCoordinateCharacteristic, aeval_coordinatePullback, aeval_entryTranslation]
  exact aeval_characteristic N z (A + ellipticCoordinateReassembly N y)

end HeatFlow
