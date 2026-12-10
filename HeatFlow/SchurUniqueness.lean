module

public import HeatFlow.SchurTriangularization
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! Phase uniqueness for ordered simple-spectrum Schur forms. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace HeatFlow

/-- An intertwiner of two triangular matrices with the same injective ordered
diagonal is itself upper triangular. No unitarity assumption is needed here. -/
theorem triangular_intertwiner_isUpperTriangular {n : ℕ}
    (T S W : Matrix (Fin n) (Fin n) ℂ)
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular)
    (hdiag : ∀ i, T i i = S i i) (hinj : Function.Injective (fun i => T i i))
    (hinter : T * W = W * S) : W.IsUpperTriangular := by
  have hall : ∀ d : ℕ, ∀ i j : Fin n, n + j.val - i.val = d → j < i → W i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hd hji
      have hleft : (T * W) i j = T i i * W i j := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_single i
        · intro k _ hki
          by_cases hik : i < k
          · have hkj : j < k := hji.trans hik
            have hm : n + j.val - k.val < d := by
              have hi := i.isLt
              have hk := k.isLt
              simp only [Fin.lt_def] at hik hji
              omega
            rw [ih _ hm k j rfl hkj, mul_zero]
          · have hki' : k < i := lt_of_le_of_ne (le_of_not_gt hik) hki
            rw [hT hki', zero_mul]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      have hright : (W * S) i j = W i j * S j j := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_single j
        · intro k _ hkj
          by_cases hkj' : k < j
          · have hki : k < i := hkj'.trans hji
            have hm : n + k.val - i.val < d := by
              have hi := i.isLt
              simp only [Fin.lt_def] at hkj' hji
              omega
            rw [ih _ hm i k rfl hki, zero_mul]
          · have hjk : j < k := lt_of_le_of_ne (le_of_not_gt hkj') (Ne.symm hkj)
            rw [hS hjk, mul_zero]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hinter
      rw [hleft, hright] at he
      have hn : T i i - S j j ≠ 0 := by
        rw [← hdiag j, sub_ne_zero]
        exact fun h => (ne_of_gt hji) (hinj h)
      have hz : (T i i - S j j) * W i j = 0 := by
        calc
          _ = T i i * W i j - W i j * S j j := by ring
          _ = 0 := sub_eq_zero.mpr he
      exact (mul_eq_zero.mp hz).resolve_left hn
  intro i j hji
  exact hall _ i j rfl hji

/-- An upper triangular unitary is diagonal. -/
theorem upperTriangular_unitary_eq_diagonal {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ)
    (hU : (U : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular) :
    (U : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun i => (U : Matrix (Fin n) (Fin n) ℂ) i i) := by
  let _ : Invertible (U : Matrix (Fin n) (Fin n) ℂ) := Unitary.isUnit_coe.invertible
  have hi := Matrix.blockTriangular_inv_of_blockTriangular hU
  rw [Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self U)] at hi
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    rcases lt_or_gt_of_ne hij with h | h
    · have hz := hi h
      simpa only [Matrix.star_apply, star_eq_zero] using hz
    · exact hU h

/-- Diagonal entries of a diagonal unitary have unit modulus. -/
theorem unitary_diagonal_norm_eq_one {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ)
    (hU : (U : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun i => (U : Matrix (Fin n) (Fin n) ℂ) i i))
    (i : Fin n) : ‖(U : Matrix (Fin n) (Fin n) ℂ) i i‖ = 1 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re)
    (Unitary.coe_star_mul_self U)
  have hzero (k : Fin n) (hki : k ≠ i) : (U : Matrix (Fin n) (Fin n) ℂ) k i = 0 := by
    conv_lhs => rw [hU]
    exact Matrix.diagonal_apply_ne _ hki
  have he : (∑ k, star ((U : Matrix (Fin n) (Fin n) ℂ) k i) * (U : Matrix (Fin n) (Fin n) ℂ) k i) =
      star ((U : Matrix (Fin n) (Fin n) ℂ) i i) * (U : Matrix (Fin n) (Fin n) ℂ) i i := by
    apply Finset.sum_eq_single i
    · intro k _ hki
      rw [hzero k hki, star_zero, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum] at h
  have he' := congrArg Complex.re he
  simp only [Complex.re_sum] at he'
  rw [he'] at h
  have hn : Complex.normSq ((U : Matrix (Fin n) (Fin n) ℂ) i i) = 1 := by
    simpa only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h
  rw [Complex.normSq_eq_norm_sq] at hn
  nlinarith [norm_nonneg ((U : Matrix (Fin n) (Fin n) ℂ) i i)]

/-- For fixed ordered simple diagonal, two unitary Schur frames differ precisely
by diagonal phases; the triangular matrices transform by the same phase conjugation. -/
theorem UnitarySchurCertificate.phase_unique {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (s t : UnitarySchurCertificate A)
    (hdiag : ∀ i, s.triangular i i = t.triangular i i)
    (hinj : Function.Injective (fun i => s.triangular i i)) :
    ∃ d : Fin n → ℂ, (∀ i, ‖d i‖ = 1) ∧
      (t.unitary : Matrix (Fin n) (Fin n) ℂ) = (s.unitary : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d ∧
      t.triangular = star (Matrix.diagonal d) * s.triangular * Matrix.diagonal d := by
  let W : Matrix.unitaryGroup (Fin n) ℂ := star s.unitary * t.unitary
  have hW : (W : Matrix (Fin n) (Fin n) ℂ) =
      star (s.unitary : Matrix (Fin n) (Fin n) ℂ) * t.unitary := by
    simp only [W, Submonoid.coe_mul, Unitary.coe_star]
  have hsU : (s.unitary : Matrix (Fin n) (Fin n) ℂ) * star (s.unitary : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self s.unitary
  have htU : (t.unitary : Matrix (Fin n) (Fin n) ℂ) * star (t.unitary : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self t.unitary
  have hleft : s.triangular * (W : Matrix (Fin n) (Fin n) ℂ) =
      star (s.unitary : Matrix (Fin n) (Fin n) ℂ) * A * t.unitary := by
    rw [← s.conjugate_eq, hW]
    calc
      _ = star (s.unitary : Matrix (Fin n) (Fin n) ℂ) * A *
        ((s.unitary : Matrix (Fin n) (Fin n) ℂ) * star (s.unitary : Matrix (Fin n) (Fin n) ℂ)) * t.unitary := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hsU]; simp
  have hright : (W : Matrix (Fin n) (Fin n) ℂ) * t.triangular =
      star (s.unitary : Matrix (Fin n) (Fin n) ℂ) * A * t.unitary := by
    rw [← t.conjugate_eq, hW]
    calc
      _ = star (s.unitary : Matrix (Fin n) (Fin n) ℂ) *
        ((t.unitary : Matrix (Fin n) (Fin n) ℂ) * star (t.unitary : Matrix (Fin n) (Fin n) ℂ)) * A * t.unitary := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [htU]; simp
  have hinter : s.triangular * (W : Matrix (Fin n) (Fin n) ℂ) = (W : Matrix (Fin n) (Fin n) ℂ) * t.triangular := hleft.trans hright.symm
  have hu := triangular_intertwiner_isUpperTriangular s.triangular t.triangular W
    s.isUpperTriangular t.isUpperTriangular hdiag hinj hinter
  have hd := upperTriangular_unitary_eq_diagonal W hu
  refine ⟨fun i => (W : Matrix (Fin n) (Fin n) ℂ) i i, unitary_diagonal_norm_eq_one W hd, ?_, ?_⟩
  · rw [← hd, hW]
    calc
      _ = 1 * (t.unitary : Matrix (Fin n) (Fin n) ℂ) := by simp
      _ = _ := by rw [← hsU]; simp only [Matrix.mul_assoc]
  · rw [← hd]
    calc
      _ = (star (W : Matrix (Fin n) (Fin n) ℂ) * W) * t.triangular := by
        rw [Unitary.coe_star_mul_self, Matrix.one_mul]
      _ = star (W : Matrix (Fin n) (Fin n) ℂ) * ((W : Matrix (Fin n) (Fin n) ℂ) * t.triangular) := by rw [Matrix.mul_assoc]
      _ = _ := by rw [← hinter, ← Matrix.mul_assoc]

end HeatFlow
