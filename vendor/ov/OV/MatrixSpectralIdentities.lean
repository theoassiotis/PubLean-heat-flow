module

public import OV.HermitianInverseSpectrum

/-! # Determinant, trace and positivity in the existing ordered spectrum -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ComplexOrder

namespace OV.MatrixModel

theorem sum_eigenvalues {N : ℕ} (A : Hermitian N) {R : Type*} [AddCommMonoid R] (f : ℝ → R) :
    (∑ i : Fin N, f (A.property.eigenvalues i)) = ∑ i : Fin N, f ((eigenvalues A).x i) := by
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
  calc
    _ = ∑ i : Fin (Fintype.card (Fin N)), f (A.property.eigenvalues₀ i) := Equiv.sum_comp e _
    _ = _ := (Equiv.sum_comp (finCongr (Fintype.card_fin N).symm)
      (fun i => f (A.property.eigenvalues₀ i))).symm

theorem trace_eq_sum_ordered {N : ℕ} (A : Hermitian N) :
    A.val.trace = ∑ i, ((eigenvalues A).x i : ℂ) := by
  rw [A.property.trace_eq_sum_eigenvalues, sum_eigenvalues]
  rfl

theorem trace_re_eq_sum_ordered {N : ℕ} (A : Hermitian N) :
    A.val.trace.re = ∑ i, (eigenvalues A).x i := by
  rw [trace_eq_sum_ordered, Complex.re_sum]
  simp

theorem exists_ordered_eigenvalue {N : ℕ} (A : Hermitian N) (j : Fin N) :
    ∃ i : Fin N, A.property.eigenvalues j = (eigenvalues A).x i := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  refine ⟨Fin.cast (Fintype.card_fin N) (e.symm j), ?_⟩
  simp only [eigenvalues, Matrix.IsHermitian.eigenvalues]
  rfl

theorem posDef_iff_ordered_eigenvalues_pos {N : ℕ} (A : Hermitian N) :
    A.val.PosDef ↔ ∀ i, 0 < (eigenvalues A).x i := by
  rw [A.property.posDef_iff_eigenvalues_pos]
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := exists_library_eigenvalue A i
    rw [hj]
    exact h j
  · intro h j
    obtain ⟨i,hi⟩ := exists_ordered_eigenvalue A j
    rw [hi]
    exact h i

theorem trace_inv_re_eq_sum_reciprocals {N : ℕ} (A : Hermitian N)
    (hA : ∀ i, 0 < (eigenvalues A).x i) :
    A.val⁻¹.trace.re = ∑ i, ((eigenvalues A).x i)⁻¹ := by
  have ht := trace_re_eq_sum_ordered (scaledInverse A)
  rw [eigenvalues_scaledInverse A hA] at ht
  have hl : (scaledInverse A).val.trace.re = 2 * A.val⁻¹.trace.re := by
    simp [scaledInverse, Matrix.trace_smul]
  have hr : (∑ i, (scaledReciprocalTuple (eigenvalues A) hA).x i) =
      2 * ∑ i, ((eigenvalues A).x i)⁻¹ := by
    change (∑ i : Fin N, 2 / (eigenvalues A).x i.rev) = _
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp Fin.revPerm (fun i => ((eigenvalues A).x i)⁻¹)
  rw [hl, hr] at ht
  linarith

end OV.MatrixModel
