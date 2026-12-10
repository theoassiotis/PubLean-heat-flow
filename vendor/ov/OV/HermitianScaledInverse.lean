module

public import OV.EnsembleLebesgueLaws
public import Mathlib.Analysis.Matrix.PosDef

/-! # The paper's scaled inverse on positive Hermitian matrices -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital

noncomputable def scaledInverse {N : ℕ} (A : Hermitian N) : Hermitian N :=
  ⟨(2 : ℂ) • A.val⁻¹, A.property.inv.smul (by simp [IsSelfAdjoint])⟩

theorem measurable_scaledInverse (N : ℕ) : Measurable (@scaledInverse N) := by
  apply Measurable.subtype_mk
  have he (A : Hermitian N) : A.val⁻¹ = (A.val.det)⁻¹ • A.val.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simp_rw [he]
  have hd : Measurable (fun A : Hermitian N => A.val.det) := continuous_subtype_val.matrix_det.measurable
  have ha : Measurable (fun A : Hermitian N => A.val.adjugate) := continuous_subtype_val.matrix_adjugate.measurable
  exact (measurable_const : Measurable (fun _ : Hermitian N => (2 : ℂ))).smul (hd.inv.smul ha)

theorem scaledInverse_conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N) :
    scaledInverse (conjugate U A) = conjugate U (scaledInverse A) := by
  have hU : (U : Matrix (Fin N) (Fin N) ℂ)⁻¹ = star (U : Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.inv_eq_left_inv (by simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U)
  have hsU : (star (U : Matrix (Fin N) (Fin N) ℂ))⁻¹ = (U : Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.inv_eq_left_inv (by simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U)
  apply Subtype.ext
  change (2 : ℂ) • ((U : Matrix (Fin N) (Fin N) ℂ) * A.val * star (U : Matrix (Fin N) (Fin N) ℂ))⁻¹ = _
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hU, hsU]
  simp only [conjugate, scaledInverse, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

theorem scaledInverse_involutive_of_det_ne_zero {N : ℕ} (A : Hermitian N) (hA : A.val.det ≠ 0) :
    scaledInverse (scaledInverse A) = A := by
  have hi : ((2 : ℂ) • A.val⁻¹)⁻¹ = (1 / 2 : ℂ) • A.val := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA)]
    norm_num [smul_smul]
  apply Subtype.ext
  change (2 : ℂ) • ((2 : ℂ) • A.val⁻¹)⁻¹ = A.val
  rw [hi, smul_smul]
  norm_num

theorem det_eq_prod_ordered_eigenvalues {N : ℕ} (A : Hermitian N) :
    A.val.det = ∏ i, ((eigenvalues A).x i : ℂ) := by
  rw [A.property.det_eq_prod_eigenvalues, prod_eigenvalues]
  rfl

theorem det_ne_zero_of_positive_eigenvalues {N : ℕ} (A : Hermitian N)
    (hA : ∀ i, 0 < (eigenvalues A).x i) : A.val.det ≠ 0 := by
  rw [det_eq_prod_ordered_eigenvalues]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.ofReal_ne_zero.mpr (hA i).ne')

noncomputable def scaledReciprocalReverse {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => 2 / x i.rev

@[simp] theorem scaledReciprocalReverse_involutive {N : ℕ} (x : Fin N → ℝ) :
    scaledReciprocalReverse (scaledReciprocalReverse x) = x := by
  funext i
  simp [scaledReciprocalReverse]

theorem scaledReciprocalReverse_strictAnti {N : ℕ} (x : Fin N → ℝ)
    (hx : StrictAnti x) (hx0 : ∀ i, 0 < x i) : StrictAnti (scaledReciprocalReverse x) := by
  intro i j hij
  exact mul_lt_mul_of_pos_left ((reciprocalReverse_strictAnti x hx hx0) hij) (by norm_num : (0 : ℝ) < 2)

theorem scaledReciprocalReverse_antitone {N : ℕ} (x : Fin N → ℝ)
    (hx : Antitone x) (hx0 : ∀ i, 0 < x i) : Antitone (scaledReciprocalReverse x) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left ((reciprocalReverse_antitone x hx hx0) hij) (by norm_num : (0 : ℝ) ≤ 2)

noncomputable def scaledReciprocalTuple {N : ℕ} (x : Tuple N) (hx : ∀ i, 0 < x.x i) : Tuple N :=
  ⟨scaledReciprocalReverse x.x, scaledReciprocalReverse_antitone x.x x.ordered hx⟩

end OV.MatrixModel
