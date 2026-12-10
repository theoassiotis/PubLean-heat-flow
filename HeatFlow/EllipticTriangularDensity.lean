module

public import HeatFlow.EllipticMatrixDensity
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace HeatFlow

theorem ellipticMatrixEnergy_eq_trace (N : Size) (A : Mat N) :
    ellipticMatrixEnergy N A = (Matrix.trace (star A * A)).re := by
  unfold ellipticMatrixEnergy Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Complex.re_sum, Fintype.sum_prod_type, Matrix.star_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem trace_unitary_similar (N : Size) (A : Mat N)
    (U : unitary (Mat N)) :
    Matrix.trace ((U : Mat N) * A * star (U : Mat N)) = Matrix.trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, one_mul]

/-- The trace density of the actual matrix law is invariant under unitary conjugation. -/
theorem ellipticMatrixDensity_unitary_similar (N : Size) (v : ℝ) (c : ℂ)
    (A : Mat N) (U : unitary (Mat N)) :
    ellipticMatrixDensity N v c ((U : Mat N) * A * star (U : Mat N)) =
      ellipticMatrixDensity N v c A := by
  have hu : star (U : Mat N) * (U : Mat N) = 1 := Unitary.coe_star_mul_self U
  have h1 : star ((U : Mat N) * A * star (U : Mat N)) *
      ((U : Mat N) * A * star (U : Mat N)) =
      (U : Mat N) * (star A * A) * star (U : Mat N) := by
    simp only [star_mul, star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Mat N)) (U : Mat N), hu, Matrix.one_mul]
  have h2 : ((U : Mat N) * A * star (U : Mat N)) ^ 2 =
      (U : Mat N) * (A ^ 2) * star (U : Mat N) := by
    simp only [pow_two, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Mat N)) (U : Mat N), hu, Matrix.one_mul]
  unfold ellipticMatrixDensity
  rw [ellipticMatrixEnergy_eq_trace, ellipticMatrixEnergy_eq_trace, h1, h2,
    trace_unitary_similar, trace_unitary_similar]

/-- Strictly upper-triangular entries contribute this part of the energy. -/
def ellipticStrictUpperEnergy (N : Size) (T : Mat N) : ℝ :=
  ∑ ij : EllipticCoordinateIndex N, (if ij.1 < ij.2 then ‖T ij.1 ij.2‖ ^ 2 else 0)

theorem ellipticMatrixEnergy_upperTriangular (N : Size) (T : Mat N)
    (hT : T.IsUpperTriangular) :
    ellipticMatrixEnergy N T =
      (∑ i : Fin (N : ℕ), ‖T i i‖ ^ 2) + ellipticStrictUpperEnergy N T := by
  unfold ellipticMatrixEnergy ellipticStrictUpperEnergy
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (∑ j : Fin (N : ℕ), (if j = i then ‖T i i‖ ^ 2 else 0)) = ‖T i i‖ ^ 2 := by
    simp
  rw [← hi, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, ne_of_gt h]
  · simp
  · have hz : T i j = 0 := hT h
    simp [hz, ne_of_lt h, not_lt_of_gt h]

theorem trace_sq_upperTriangular (N : Size) (T : Mat N)
    (hT : T.IsUpperTriangular) :
    Matrix.trace (T ^ 2) = ∑ i : Fin (N : ℕ), T i i ^ 2 := by
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_
  intro j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · rw [hT h, zero_mul]
  · rw [hT h, mul_zero]

/-- On an upper triangular matrix the diagonal entries give separate scalar
elliptic weights. The remaining Gaussian factor is independent of the diagonal. -/
theorem ellipticMatrixDensity_upperTriangular (N : Size) (v : ℝ) (c : ℂ)
    (T : Mat N) (hT : T.IsUpperTriangular) :
    ellipticMatrixDensity N v c T =
      (∏ i : Fin (N : ℕ), ellipticEntryDensity N v c (T i i)) *
        (((N : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c‖ ^ 2))) ^
          ((N : ℕ) ^ 2 - (N : ℕ)) *
          Real.exp (-(N : ℝ) * v * ellipticStrictUpperEnergy N T / (v ^ 2 - ‖c‖ ^ 2))) := by
  unfold ellipticMatrixDensity ellipticEntryDensity
  rw [ellipticMatrixEnergy_upperTriangular N T hT, trace_sq_upperTriangular N T hT,
    Finset.mul_sum, Complex.re_sum]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hs : (∑ i : Fin (N : ℕ), -(N : ℝ) *
      (v * ‖T i i‖ ^ 2 - (star c * T i i ^ 2).re) / (v ^ 2 - ‖c‖ ^ 2)) =
      -(N : ℝ) * (v * (∑ i : Fin (N : ℕ), ‖T i i‖ ^ 2) -
        ∑ i : Fin (N : ℕ), (star c * T i i ^ 2).re) / (v ^ 2 - ‖c‖ ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [hs, mul_mul_mul_comm, ← pow_add, ← Real.exp_add,
    Nat.add_sub_of_le (by simpa [pow_two] using Nat.le_mul_self (N : ℕ))]
  congr 2
  ring

end HeatFlow
