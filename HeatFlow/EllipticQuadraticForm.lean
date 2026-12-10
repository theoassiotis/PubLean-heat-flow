module

public import HeatFlow.EllipticEntryCoordinates
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace HeatFlow

private theorem sum_eq_of_swap_pair {K : Type*} [Field K] [CharZero K]
    (N : Size) (f g : EllipticCoordinateIndex N → K)
    (h : ∀ i j, f (i,j) + f (j,i) = g (i,j) + g (j,i)) :
    ∑ p, f p = ∑ p, g p := by
  have hf : (∑ p : EllipticCoordinateIndex N, f p.swap) = ∑ p, f p :=
    Equiv.sum_comp (Equiv.prodComm _ _) f
  have hg : (∑ p : EllipticCoordinateIndex N, g p.swap) = ∑ p, g p :=
    Equiv.sum_comp (Equiv.prodComm _ _) g
  have hh : (∑ p : EllipticCoordinateIndex N, (f p + f p.swap)) =
      ∑ p : EllipticCoordinateIndex N, (g p + g p.swap) :=
    Finset.sum_congr rfl (fun p _ => h p.1 p.2)
  apply mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)
  simpa only [Finset.sum_add_distrib, hf, hg, ← two_mul] using hh

private theorem normSq_ellipticCoordinateScale : Complex.normSq ellipticCoordinateScale = 1 / 2 := by
  unfold ellipticCoordinateScale
  simp only [Complex.normSq_inv, Complex.normSq_ofReal]
  rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem normSq_reassembly_pair (x y : ℂ) :
    Complex.normSq (ellipticCoordinateScale * (x + y)) +
      Complex.normSq (ellipticCoordinateScale * (x - y)) =
      Complex.normSq x + Complex.normSq y := by
  simp only [Complex.normSq_mul, normSq_ellipticCoordinateScale]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- The squared Hilbert–Schmidt norm is unchanged by reassembly. -/
theorem sum_norm_sq_ellipticEntryReassembly (N : Size) (y : EllipticCoordinateSpace N) :
    ∑ ij, ‖ellipticEntryReassembly N y ij‖ ^ 2 = ∑ ij, ‖y ij‖ ^ 2 := by
  simp_rw [← Complex.normSq_eq_norm_sq]
  apply sum_eq_of_swap_pair
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ellipticEntryReassembly_upper N y h, ellipticEntryReassembly_lower N y h]
    exact normSq_reassembly_pair _ _
  · simp [ellipticCoordinateAlpha, ellipticCoordinateBeta]
  · rw [ellipticEntryReassembly_lower N y h, ellipticEntryReassembly_upper N y h,
      add_comm (Complex.normSq _), add_comm (Complex.normSq (y (i,j)))]
    exact normSq_reassembly_pair _ _

/-- The signed sum of squares in the independent coordinates equals
`Tr(A²)` after reassembly. -/
theorem sum_signed_sq_eq_trace_ellipticCoordinateReassembly (N : Size)
    (y : EllipticCoordinateSpace N) :
    (∑ ij : EllipticCoordinateIndex N,
      (if ij.1 ≤ ij.2 then (1 : ℂ) else -1) * y ij ^ 2) =
      Matrix.trace (ellipticCoordinateReassembly N y ^ 2) := by
  rw [pow_two]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  rw [← Fintype.sum_prod_type (fun p : EllipticCoordinateIndex N =>
    ellipticCoordinateReassembly N y p.1 p.2 * ellipticCoordinateReassembly N y p.2 p.1)]
  change (∑ ij : EllipticCoordinateIndex N,
      (if ij.1 ≤ ij.2 then (1 : ℂ) else -1) * y ij ^ 2) =
      ∑ ij : EllipticCoordinateIndex N,
        ellipticEntryReassembly N y ij * ellipticEntryReassembly N y ij.swap
  apply sum_eq_of_swap_pair
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [Prod.swap_prod_mk, h.le, not_le_of_gt h,
      ite_true, ite_false, one_mul, neg_one_mul]
    rw [ellipticEntryReassembly_upper N y h, ellipticEntryReassembly_lower N y h]
    linear_combination (-2) * (y (i,j) ^ 2 - y (j,i) ^ 2) * ellipticCoordinateScale_sq
  · simp [ellipticCoordinateAlpha, ellipticCoordinateBeta, pow_two]
  · simp only [Prod.swap_prod_mk, h.le, not_le_of_gt h,
      ite_true, ite_false, one_mul, neg_one_mul]
    rw [ellipticEntryReassembly_lower N y h, ellipticEntryReassembly_upper N y h]
    linear_combination (-2) * (y (j,i) ^ 2 - y (i,j) ^ 2) * ellipticCoordinateScale_sq

end HeatFlow
