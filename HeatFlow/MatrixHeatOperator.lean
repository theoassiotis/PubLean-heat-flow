module

public import HeatFlow.MatrixHeatAlgebra
public import Mathlib.Algebra.Module.LinearMap.End

@[expose] public section
noncomputable section

open Finset MvPolynomial

namespace HeatFlow.MatrixHeatAlgebra

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The matrix-entry contraction of the formal Hessian. -/
def entryLaplacian : Module.End R (MvPolynomial (Option (n × n)) R) :=
  ∑ i : n, ∑ j : n,
    (pderiv (some (i, j))).toLinearMap.comp (pderiv (some (j, i))).toLinearMap

/-- Differentiation in the formal spectral variable. -/
def spectralDerivative : Module.End R (MvPolynomial (Option (n × n)) R) :=
  (pderiv none).toLinearMap

omit [DecidableEq n] in
@[simp]
theorem entryLaplacian_apply (p : MvPolynomial (Option (n × n)) R) :
    entryLaplacian p = ∑ i : n, ∑ j : n,
      pderiv (some (i, j)) (pderiv (some (j, i)) p) := by
  simp [entryLaplacian]

omit [Fintype n] [DecidableEq n] in
@[simp]
theorem spectralDerivative_apply (p : MvPolynomial (Option (n × n)) R) :
    spectralDerivative p = pderiv none p := rfl

omit [DecidableEq n] in
/-- The entry contraction commutes with spectral differentiation on every polynomial. -/
theorem entryLaplacian_commute_spectralDerivative :
    Commute (entryLaplacian (R := R) (n := n)) spectralDerivative := by
  apply LinearMap.ext
  intro p
  simp only [mul_apply_eq_comp, entryLaplacian_apply, spectralDerivative_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [pderiv_comm (some (j, i)) none, pderiv_comm (some (i, j)) none]

/-- On the universal characteristic polynomial, the contraction is minus the
second spectral derivative. -/
theorem entryLaplacian_characteristic :
    entryLaplacian (characteristic (R := R) n) =
      -(spectralDerivative ^ 2) (characteristic (R := R) n) := by
  simpa only [entryLaplacian_apply, pow_two, mul_apply_eq_comp,
    spectralDerivative_apply] using (characteristic_hessian (R := R) (n := n))

/-- Repeated entry contractions on the determinant become even spectral derivatives. -/
theorem entryLaplacian_pow_characteristic (k : ℕ) :
    (entryLaplacian ^ k) (characteristic (R := R) n) =
      (-1 : R) ^ k • (spectralDerivative ^ (2 * k)) (characteristic (R := R) n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc := congrArg (fun f : Module.End R (MvPolynomial (Option (n × n)) R) =>
      f (characteristic (R := R) n))
      ((entryLaplacian_commute_spectralDerivative (R := R) (n := n)).pow_right (2 * k)).eq
    change entryLaplacian ((spectralDerivative ^ (2 * k)) (characteristic (R := R) n)) =
      (spectralDerivative ^ (2 * k)) (entryLaplacian (characteristic (R := R) n)) at hc
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hc,
      entryLaplacian_characteristic, map_neg, ← mul_apply_eq_comp, ← pow_add]
    have he : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [he, pow_succ, mul_smul, neg_one_smul]

/-- Function-iterate form of the same deterministic identity. -/
theorem entryLaplacian_iterate_characteristic (k : ℕ) :
    (entryLaplacian (R := R) (n := n))^[k] (characteristic (R := R) n) =
      (-1 : R) ^ k • (spectralDerivative (R := R) (n := n))^[2 * k]
        (characteristic (R := R) n) := by
  simpa only [pow_apply_eq_iterate] using
    (entryLaplacian_pow_characteristic (R := R) (n := n) k)

/-- An arbitrary finite polynomial in the entry contraction. -/
def matrixOperatorSum (cutoff : ℕ) (coefficient : ℕ → R)
    (p : MvPolynomial (Option (n × n)) R) : MvPolynomial (Option (n × n)) R :=
  ∑ k ∈ Finset.range cutoff, coefficient k • (entryLaplacian ^ k) p

/-- The corresponding finite sum of even spectral derivatives. -/
def spectralOperatorSum (cutoff : ℕ) (coefficient : ℕ → R)
    (p : MvPolynomial (Option (n × n)) R) : MvPolynomial (Option (n × n)) R :=
  ∑ k ∈ Finset.range cutoff, coefficient k • (spectralDerivative ^ (2 * k)) p

/-- Every finite entry-operator sum transfers with the same cutoff and an exact
factor `(-1)^k` in its coefficient. -/
theorem matrixOperatorSum_characteristic (cutoff : ℕ) (coefficient : ℕ → R) :
    matrixOperatorSum cutoff coefficient (characteristic (R := R) n) =
      spectralOperatorSum cutoff (fun k => coefficient k * (-1) ^ k)
        (characteristic (R := R) n) := by
  simp only [matrixOperatorSum, spectralOperatorSum, entryLaplacian_pow_characteristic,
    mul_smul]

section Field

variable {K : Type*} [Field K]

/-- The finite exponential of the entry contraction, with its cutoff explicit. -/
def matrixHeatSum (cutoff : ℕ) (a : K)
    (p : MvPolynomial (Option (n × n)) K) : MvPolynomial (Option (n × n)) K :=
  matrixOperatorSum cutoff (fun k => a ^ k / (k.factorial : K)) p

/-- The finite exponential of the second spectral derivative. -/
def spectralHeatSum (cutoff : ℕ) (a : K)
    (p : MvPolynomial (Option (n × n)) K) : MvPolynomial (Option (n × n)) K :=
  spectralOperatorSum cutoff (fun k => a ^ k / (k.factorial : K)) p

/-- Matrix and spectral finite heat sums agree on the determinant after reversing
the parameter sign. No degree or cutoff convention is hidden in this identity. -/
theorem matrixHeatSum_characteristic (cutoff : ℕ) (a : K) :
    matrixHeatSum cutoff a (characteristic (R := K) n) =
      spectralHeatSum cutoff (-a) (characteristic (R := K) n) := by
  rw [matrixHeatSum, matrixOperatorSum_characteristic, spectralHeatSum]
  congr 1
  funext k
  rw [neg_pow a k]
  simp only [div_eq_mul_inv]
  ring

end Field

end HeatFlow.MatrixHeatAlgebra
