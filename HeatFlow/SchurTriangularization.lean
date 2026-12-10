module

public import HeatFlow.Definitions
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Finite unitary Schur certificates and their characteristic-polynomial consequences.
No measure disintegration, chart, or Jacobian assertion is made here. -/

@[expose] public section
noncomputable section
open Matrix Polynomial Finset
namespace HeatFlow

/-- A unitary upper-triangular decomposition with explicit reconstruction. -/
structure UnitarySchurCertificate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) where
  unitary : Matrix.unitaryGroup (Fin n) ℂ
  triangular : Matrix (Fin n) (Fin n) ℂ
  isUpperTriangular : triangular.IsUpperTriangular
  reconstruct : A = (unitary : Matrix (Fin n) (Fin n) ℂ) * triangular *
    star (unitary : Matrix (Fin n) (Fin n) ℂ)

namespace UnitarySchurCertificate
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (s : UnitarySchurCertificate A)

theorem conjugate_eq : star (s.unitary : Matrix (Fin n) (Fin n) ℂ) * A *
    (s.unitary : Matrix (Fin n) (Fin n) ℂ) = s.triangular := by
  rcases s with ⟨U, T, hT, hA⟩
  change star (U : Matrix (Fin n) (Fin n) ℂ) * A * U = T
  rw [hA]
  have h := Unitary.coe_star_mul_self U
  calc
    _ = (star (U : Matrix (Fin n) (Fin n) ℂ) * U) * T *
      (star (U : Matrix (Fin n) (Fin n) ℂ) * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp

theorem charpoly_eq : A.charpoly = ∏ i : Fin n, (X - C (s.triangular i i)) := by
  conv_lhs => rw [s.reconstruct]
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul]
  exact Matrix.charpoly_of_isUpperTriangular _ s.isUpperTriangular

/-- The diagonal list retains every algebraic multiplicity, including repeated eigenvalues. -/
theorem roots_eq : A.charpoly.roots = (Finset.univ.val.map (fun i => s.triangular i i)) := by
  rw [s.charpoly_eq, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C]
    simp
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _)

theorem det_eq : A.det = ∏ i : Fin n, s.triangular i i := by
  conv_lhs => rw [s.reconstruct]
  rw [Matrix.det_mul, Matrix.det_mul]
  have h := congrArg Matrix.det (Unitary.coe_star_mul_self s.unitary)
  rw [Matrix.det_mul, Matrix.det_one] at h
  calc
    _ = (star (s.unitary : Matrix (Fin n) (Fin n) ℂ)).det *
        (s.unitary : Matrix (Fin n) (Fin n) ℂ).det * s.triangular.det := by ring
    _ = _ := by rw [h, one_mul]; exact Matrix.det_of_isUpperTriangular s.isUpperTriangular

end UnitarySchurCertificate
/-- A complex square matrix of positive dimension admits an orthonormal coordinate
system whose first vector is an eigenvector. -/
theorem exists_unitary_eigenvector_first (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    ∃ (U : Matrix.unitaryGroup (Fin (n+1)) ℂ) (ζ : ℂ),
      ∀ i, (A * (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) i 0 = ζ * (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i 0 := by
  let f : Module.End ℂ (EuclideanSpace ℂ (Fin (n+1))) := Matrix.toEuclideanLin A
  obtain ⟨ζ, hζ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨x, hx⟩ := hζ.exists_hasEigenvector
  let v : EuclideanSpace ℂ (Fin (n+1)) := (‖x‖⁻¹ : ℂ) • x
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hx.2
  have hfv : f v = ζ • v := by
    simp only [v, map_smul, hx.apply_eq_smul, smul_smul]
    congr 1
    ring
  have ho : Orthonormal ℂ (({0} : Set (Fin (n+1))).domRestrict (fun _ => v)) := by
    rw [orthonormal_subsingleton_iff]
    exact fun _ => hv
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = v := hb 0 (by simp)
  let U : Matrix.unitaryGroup (Fin (n+1)) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin (n+1)) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin (n+1)) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have hU (i j) : (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i j = b j i := by
    simp [U, Module.Basis.toMatrix_apply]
  refine ⟨U, ζ, ?_⟩
  intro i
  have he := congrArg (fun y : EuclideanSpace ℂ (Fin (n+1)) => y i) hfv
  change (∑ j, A i j * v j) = ζ * v i at he
  simpa only [Matrix.mul_apply, hU, hb0] using he

/-- Extend a unitary matrix by the identity on the first coordinate. -/
def schurLiftUnitary {n : ℕ} (V : Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix.unitaryGroup (Fin (n+1)) ℂ := by
  let W : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
      (fun i => Fin.cases 0 (fun j => (V : Matrix (Fin n) (Fin n) ℂ) i j) j) i
  refine ⟨W, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  have hV := Unitary.coe_star_mul_self V
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [W]
  · simp [W, Ne.symm (Fin.succ_ne_zero j)]
  · simp [W]
  · have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hV
    simpa [W, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h

@[simp] theorem schurLiftUnitary_zero_zero {n : ℕ} (V : Matrix.unitaryGroup (Fin n) ℂ) :
    (schurLiftUnitary V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 0 0 = 1 := rfl
@[simp] theorem schurLiftUnitary_zero_succ {n : ℕ} (V : Matrix.unitaryGroup (Fin n) ℂ) (j : Fin n) :
    (schurLiftUnitary V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 0 j.succ = 0 := rfl
@[simp] theorem schurLiftUnitary_succ_zero {n : ℕ} (V : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    (schurLiftUnitary V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i.succ 0 = 0 := rfl
@[simp] theorem schurLiftUnitary_succ_succ {n : ℕ} (V : Matrix.unitaryGroup (Fin n) ℂ) (i j : Fin n) :
    (schurLiftUnitary V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i.succ j.succ = V i j := rfl

/-- The first eigenvector column produces a zero lower-left block. -/
theorem unitary_eigenvector_first_lower_left {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (U : Matrix.unitaryGroup (Fin (n+1)) ℂ) (ζ : ℂ)
    (h : ∀ i, (A * (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) i 0 = ζ * U i 0)
    (i : Fin n) :
    (star (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * A * U) i.succ 0 = 0 := by
  have hU := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => M i.succ 0)
    (Unitary.coe_star_mul_self U)
  rw [Matrix.one_apply_ne (Fin.succ_ne_zero i)] at hU
  rw [Matrix.mul_assoc]
  change (∑ k, star (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i.succ k *
    (A * (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) k 0) = 0
  simp_rw [h]
  calc
    _ = ζ * ((star (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * U) i.succ 0) := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 0 := by rw [hU, mul_zero]

/-- The lower-right compression transforms by the smaller unitary. -/
theorem schurLift_conjugate_succ_succ {n : ℕ}
    (C : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) (i j : Fin n) :
    (star (schurLiftUnitary V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * C * schurLiftUnitary V)
      i.succ j.succ =
    (star (V : Matrix (Fin n) (Fin n) ℂ) * C.submatrix Fin.succ Fin.succ * V) i j := by
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_succ]
  simp

/-- A zero lower-left block remains zero under the lifted smaller unitary. -/
theorem schurLift_conjugate_succ_zero {n : ℕ}
    (C : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ)
    (hC : ∀ i : Fin n, C i.succ 0 = 0) (i : Fin n) :
    (star (schurLiftUnitary V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * C * schurLiftUnitary V)
      i.succ 0 = 0 := by
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_succ]
  simp [hC]

private theorem unitary_conjugate_reconstruct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    A = (U : Matrix (Fin n) (Fin n) ℂ) *
      (star (U : Matrix (Fin n) (Fin n) ℂ) * A * U) * star (U : Matrix (Fin n) (Fin n) ℂ) := by
  have hU : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U
  calc
    _ = 1 * A * 1 := by simp
    _ = _ := by rw [← hU]; simp only [Matrix.mul_assoc]

/-- Complex unitary Schur triangularization in every finite dimension. -/
theorem exists_unitarySchurCertificate (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Nonempty (UnitarySchurCertificate A) := by
  induction n with
  | zero =>
      refine ⟨⟨1, A, ?_, ?_⟩⟩
      · intro i j _
        exact Fin.elim0 i
      · simp
  | succ n ih =>
      obtain ⟨U, ζ, hζ⟩ := exists_unitary_eigenvector_first n A
      let C : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := star (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * A * U
      let D := C.submatrix Fin.succ Fin.succ
      obtain ⟨s⟩ := ih D
      let W := schurLiftUnitary s.unitary
      let T : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := star (W : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * C * W
      have hC (i : Fin n) : C i.succ 0 = 0 := unitary_eigenvector_first_lower_left A U ζ hζ i
      have hblock (i j : Fin n) : T i.succ j.succ = s.triangular i j := by
        change (star (schurLiftUnitary s.unitary : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * C * schurLiftUnitary s.unitary) i.succ j.succ = _
        rw [schurLift_conjugate_succ_succ]
        exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) s.conjugate_eq
      have hT : T.IsUpperTriangular := by
        intro i j hij
        change j < i at hij
        revert hij
        refine Fin.cases ?_ (fun i => ?_) i
        · intro hij
          exact (Fin.not_lt_zero j hij).elim
        · refine Fin.cases ?_ (fun j => ?_) j
          · intro _
            exact schurLift_conjugate_succ_zero C s.unitary hC i
          · intro hij
            rw [hblock]
            exact s.isUpperTriangular (Fin.succ_lt_succ_iff.mp hij)
      refine ⟨⟨U * W, T, hT, ?_⟩⟩
      have hTQ : T = star ((U * W : Matrix.unitaryGroup (Fin (n+1)) ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * A * (U * W : Matrix.unitaryGroup (Fin (n+1)) ℂ) := by
        have hUW : ((U * W : Matrix.unitaryGroup (Fin (n+1)) ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) =
            (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * W := rfl
        rw [hUW, star_mul]
        simp only [T, C, Matrix.mul_assoc]
      rw [hTQ]
      exact unitary_conjugate_reconstruct A (U * W)

/-- Conventional existential form of complex Schur triangularization. -/
theorem exists_unitary_schur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (U : Matrix.unitaryGroup (Fin n) ℂ) (T : Matrix (Fin n) (Fin n) ℂ),
      T.IsUpperTriangular ∧ A = (U : Matrix (Fin n) (Fin n) ℂ) * T * star (U : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨s⟩ := exists_unitarySchurCertificate n A
  exact ⟨s.unitary, s.triangular, s.isUpperTriangular, s.reconstruct⟩

end HeatFlow
