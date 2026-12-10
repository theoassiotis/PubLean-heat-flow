module

public import HeatFlow.SchurUniqueness
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-! Prescribed diagonal orderings for finite complex Schur decompositions. -/

@[expose] public section
noncomputable section
open Matrix Polynomial Finset
namespace HeatFlow

/-- Every prescribed unit vector extends to the first column of a unitary matrix. -/
theorem exists_unitary_first_column_of_norm_eq_one (n : ℕ)
    (v : EuclideanSpace ℂ (Fin (n+1))) (hv : ‖v‖ = 1) :
    ∃ U : Matrix.unitaryGroup (Fin (n+1)) ℂ,
      ∀ i, (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i 0 = v i := by
  have ho : Orthonormal ℂ (({0} : Set (Fin (n+1))).domRestrict (fun _ => v)) := by
    rw [orthonormal_subsingleton_iff]
    exact fun _ => hv
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = v := hb 0 (by simp)
  let U : Matrix.unitaryGroup (Fin (n+1)) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin (n+1)) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin (n+1)) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U, ?_⟩
  intro i
  simpa [U, Module.Basis.toMatrix_apply] using congrArg (fun x : EuclideanSpace ℂ (Fin (n+1)) => x i) hb0

/-- A prescribed characteristic root can be placed first in unitary Schur coordinates. -/
theorem exists_unitary_eigenvector_first_of_isRoot (n : ℕ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (ζ : ℂ) (hζ : A.charpoly.IsRoot ζ) :
    ∃ U : Matrix.unitaryGroup (Fin (n+1)) ℂ,
      ∀ i, (A * (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) i 0 = ζ * (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i 0 := by
  let f : Module.End ℂ (EuclideanSpace ℂ (Fin (n+1))) := Matrix.toEuclideanLin A
  have hf : f.charpoly = A.charpoly := by
    change (Matrix.toEuclideanLin A).charpoly = A.charpoly
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
  obtain ⟨x, hx⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly f ζ).mpr (hf.symm ▸ hζ)).exists_hasEigenvector
  let v : EuclideanSpace ℂ (Fin (n+1)) := (‖x‖⁻¹ : ℂ) • x
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hx.2
  have hfv : f v = ζ • v := by
    simp only [v, map_smul, hx.apply_eq_smul, smul_smul]
    congr 1
    ring
  obtain ⟨U, hU⟩ := exists_unitary_first_column_of_norm_eq_one n v hv
  refine ⟨U, ?_⟩
  intro i
  have he := congrArg (fun y : EuclideanSpace ℂ (Fin (n+1)) => y i) hfv
  change (∑ j, A i j * v j) = ζ * v i at he
  simpa only [Matrix.mul_apply, hU] using he

/-- Removing the first zero lower-left block factors the characteristic polynomial. -/
theorem charpoly_eq_first_mul_compression {n : ℕ}
    (C : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hC : ∀ i : Fin n, C i.succ 0 = 0) :
    C.charpoly = (X - Polynomial.C (C 0 0)) * (C.submatrix Fin.succ Fin.succ).charpoly := by
  have hsub : C.charmatrix.submatrix Fin.succ Fin.succ =
      (C.submatrix Fin.succ Fin.succ).charmatrix := by
    ext i j
    simp [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.charmatrix_apply_eq]
  have hz : ∑ i : Fin n, (-1 : ℂ[X]) ^ (i.succ : ℕ) * C.charmatrix i.succ 0 *
      (C.charmatrix.submatrix i.succ.succAbove Fin.succ).det = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero i), hC i, Polynomial.C_0, neg_zero, mul_zero, zero_mul]
  rw [hz, add_zero]
  simp only [Fin.succAbove_zero, hsub, Matrix.charpoly]

private theorem unitary_eigenvector_first_diagonal {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (U : Matrix.unitaryGroup (Fin (n+1)) ℂ) (ζ : ℂ)
    (h : ∀ i, (A * (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) i 0 = ζ * U i 0) :
    (star (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * A * U) 0 0 = ζ := by
  have hU := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => M 0 0)
    (Unitary.coe_star_mul_self U)
  rw [Matrix.one_apply_eq] at hU
  rw [Matrix.mul_assoc]
  change (∑ k, star (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 0 k *
    (A * (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) k 0) = ζ
  simp_rw [h]
  calc
    _ = ζ * ((star (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * U) 0 0) := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ζ := by rw [hU, mul_one]

/-- Every prescribed ordering of the characteristic roots occurs as the diagonal
of a unitary Schur form. Repeated roots are allowed in this existence statement. -/
theorem exists_unitarySchurCertificate_of_charpoly_eq_prod {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℂ)
    (hpoly : A.charpoly = ∏ i, (X - Polynomial.C (ζ i))) :
    ∃ s : UnitarySchurCertificate A, ∀ i, s.triangular i i = ζ i := by
  induction n with
  | zero =>
      obtain ⟨s⟩ := exists_unitarySchurCertificate 0 A
      exact ⟨s, fun i => Fin.elim0 i⟩
  | succ n ih =>
      have hroot : A.charpoly.IsRoot (ζ 0) := by
        change Polynomial.eval (ζ 0) A.charpoly = 0
        rw [hpoly, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
      obtain ⟨U, hζ⟩ := exists_unitary_eigenvector_first_of_isRoot n A (ζ 0) hroot
      let C : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := star (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * A * U
      let D := C.submatrix Fin.succ Fin.succ
      have hC (i : Fin n) : C i.succ 0 = 0 := unitary_eigenvector_first_lower_left A U (ζ 0) hζ i
      have hC00 : C 0 0 = ζ 0 := unitary_eigenvector_first_diagonal A U (ζ 0) hζ
      have hUU : (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * star (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) = 1 := by
        simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U
      have hcharC : C.charpoly = A.charpoly := by
        change (star (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * A * U).charpoly = A.charpoly
        rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      have hcomp : C.charpoly = (X - Polynomial.C (ζ 0)) * D.charpoly := by
        rw [charpoly_eq_first_mul_compression C hC, hC00]
      have hD : D.charpoly = ∏ i : Fin n, (X - Polynomial.C (ζ i.succ)) := by
        apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (ζ 0))
        exact hcomp.symm.trans (hcharC.trans (hpoly.trans (Fin.prod_univ_succ _)))
      obtain ⟨s, hs⟩ := ih D (fun i => ζ i.succ) hD
      let W := schurLiftUnitary s.unitary
      let T : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := star (W : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * C * W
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
      have hTQ : T = star ((U * W : Matrix.unitaryGroup (Fin (n+1)) ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * A * (U * W : Matrix.unitaryGroup (Fin (n+1)) ℂ) := by
        simp only [T, C, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
      have hrec : A = ((U * W : Matrix.unitaryGroup (Fin (n+1)) ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * T *
          star ((U * W : Matrix.unitaryGroup (Fin (n+1)) ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := by
        rw [hTQ]
        let Q := U * W
        have hQ : (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * star (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) = 1 := by
          simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self Q
        change A = (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * (star (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * A * Q) * star (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
        calc
          _ = 1 * A * 1 := by simp
          _ = _ := by rw [← hQ]; simp only [Matrix.mul_assoc]
      refine ⟨⟨U * W, T, hT, hrec⟩, ?_⟩
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · change T 0 0 = ζ 0
        simp only [T, W, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_succ]
        simpa using hC00
      · exact (hblock i i).trans (hs i)

/-- Two enumerations of the same simple multiset differ by a unique permutation. -/
theorem existsUnique_perm_of_multiset_eq {n : ℕ} {α : Type*}
    (a b : Fin n → α) (ha : Function.Injective a)
    (hm : Finset.univ.val.map a = Finset.univ.val.map b) :
    ∃! p : Equiv.Perm (Fin n), ∀ i, b i = a (p i) := by
  classical
  have hn : (Finset.univ.val.map b).Nodup := hm ▸ Finset.univ.nodup.map ha
  have hb : Function.Injective b := by
    intro i j hij
    exact Multiset.inj_on_of_nodup_map hn i (by simp) j (by simp) hij
  have hex (i : Fin n) : ∃ j, a j = b i := by
    have hmem : b i ∈ Finset.univ.val.map a := by rw [hm]; simp
    simpa using hmem
  let f : Fin n → Fin n := fun i => (hex i).choose
  have hf (i) : a (f i) = b i := (hex i).choose_spec
  have hfi : Function.Injective f := by
    intro i j hij
    apply hb
    rw [← hf i, ← hf j, hij]
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective f (⟨hfi, Finite.surjective_of_injective hfi⟩)
  refine ⟨p, fun i => (hf i).symm, ?_⟩
  intro q hq
  apply Equiv.ext
  intro i
  apply ha
  exact (hq i).symm.trans (hf i).symm

private theorem roots_prod_linear {n : ℕ} (a : Fin n → ℂ) :
    (∏ i, (X - Polynomial.C (a i))).roots = Finset.univ.val.map a := by
  rw [Polynomial.roots_prod]
  · simp
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _)

/-- Every Schur form for a simple characteristic polynomial has one unique
permutation of the prescribed diagonal, with algebraic multiplicity retained. -/
theorem UnitarySchurCertificate.existsUnique_diagonal_permutation {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (s : UnitarySchurCertificate A)
    (a : Fin n → ℂ) (ha : Function.Injective a)
    (hpoly : A.charpoly = ∏ i, (X - Polynomial.C (a i))) :
    ∃! p : Equiv.Perm (Fin n), ∀ i, s.triangular i i = a (p i) := by
  apply existsUnique_perm_of_multiset_eq a (fun i => s.triangular i i) ha
  rw [← roots_prod_linear, ← hpoly, s.roots_eq]

/-- The unique ordering permutation belonging to a simple-spectrum Schur certificate. -/
def schurOrderingPermutation {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (a : Fin n → ℂ) (ha : Function.Injective a)
    (hpoly : A.charpoly = ∏ i, (X - Polynomial.C (a i))) (s : UnitarySchurCertificate A) :
    Equiv.Perm (Fin n) := (s.existsUnique_diagonal_permutation a ha hpoly).choose

theorem schurOrderingPermutation_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (a : Fin n → ℂ) (ha : Function.Injective a)
    (hpoly : A.charpoly = ∏ i, (X - Polynomial.C (a i))) (s : UnitarySchurCertificate A) (i : Fin n) :
    s.triangular i i = a (schurOrderingPermutation a ha hpoly s i) :=
  (s.existsUnique_diagonal_permutation a ha hpoly).choose_spec.1 i

theorem schurOrderingPermutation_eq_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (a : Fin n → ℂ) (ha : Function.Injective a)
    (hpoly : A.charpoly = ∏ i, (X - Polynomial.C (a i))) (s t : UnitarySchurCertificate A) :
    schurOrderingPermutation a ha hpoly s = schurOrderingPermutation a ha hpoly t ↔
      ∀ i, s.triangular i i = t.triangular i i := by
  constructor
  · intro h i
    rw [schurOrderingPermutation_spec a ha hpoly s i, h, ← schurOrderingPermutation_spec a ha hpoly t i]
  · intro h
    apply Equiv.ext
    intro i
    apply ha
    exact (schurOrderingPermutation_spec a ha hpoly s i).symm.trans
      ((h i).trans (schurOrderingPermutation_spec a ha hpoly t i))

/-- The actual diagonal-phase relation, including transformation of both frame and triangular form. -/
def SchurPhaseEquivalent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (s t : UnitarySchurCertificate A) : Prop :=
  ∃ d : Fin n → ℂ, (∀ i, ‖d i‖ = 1) ∧
    (t.unitary : Matrix (Fin n) (Fin n) ℂ) = (s.unitary : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d ∧
    t.triangular = star (Matrix.diagonal d) * s.triangular * Matrix.diagonal d

/-- With simple spectrum, equality of ordered diagonals is exactly equality modulo phases. -/
theorem schurPhaseEquivalent_iff_diagonal_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (s t : UnitarySchurCertificate A) (hinj : Function.Injective (fun i => s.triangular i i)) :
    SchurPhaseEquivalent s t ↔ ∀ i, s.triangular i i = t.triangular i i := by
  constructor
  · rintro ⟨d, hd, _, ht⟩ i
    have hn : star (d i) * d i = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hd i]
      norm_num
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) ht
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    change t.triangular i i = star (d i) * s.triangular i i * d i at he
    calc
      _ = 1 * s.triangular i i := by simp
      _ = (star (d i) * d i) * s.triangular i i := by rw [hn]
      _ = star (d i) * s.triangular i i * d i := by ring
      _ = _ := he.symm
  · exact fun h => s.phase_unique t h hinj

/-- The phase-class setoid is represented by its ordered diagonal. On simple
spectrum it is exactly `SchurPhaseEquivalent`, as proved above. -/
def schurPhaseSetoid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Setoid (UnitarySchurCertificate A) :=
  Setoid.ker (fun s : UnitarySchurCertificate A => fun i => s.triangular i i)

/-- Under the simple-spectrum hypothesis, the quotient relation is literally the
proved phase relation, rather than a merely formal diagonal identification. -/
theorem schurPhaseSetoid_rel_iff_phaseEquivalent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (a : Fin n → ℂ) (ha : Function.Injective a)
    (hpoly : A.charpoly = ∏ i, (X - Polynomial.C (a i))) (s t : UnitarySchurCertificate A) :
    (schurPhaseSetoid A).r s t ↔ SchurPhaseEquivalent s t := by
  have hs : Function.Injective (fun i => s.triangular i i) := by
    intro i j hij
    apply (schurOrderingPermutation a ha hpoly s).injective
    apply ha
    rw [← schurOrderingPermutation_spec a ha hpoly s i,
      ← schurOrderingPermutation_spec a ha hpoly s j]
    exact hij
  rw [schurPhaseEquivalent_iff_diagonal_eq s t hs]
  change (fun i => s.triangular i i) = (fun i => t.triangular i i) ↔ _
  exact funext_iff

/-- Every permutation occurs among Schur certificates of a simple-spectrum matrix. -/
theorem schurOrderingPermutation_surjective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (a : Fin n → ℂ) (ha : Function.Injective a)
    (hpoly : A.charpoly = ∏ i, (X - Polynomial.C (a i))) :
    Function.Surjective (schurOrderingPermutation a ha hpoly) := by
  intro p
  have hp : A.charpoly = ∏ i, (X - Polynomial.C (a (p i))) :=
    hpoly.trans (Equiv.prod_comp p (fun z => X - Polynomial.C (a z))).symm
  obtain ⟨s, hs⟩ := exists_unitarySchurCertificate_of_charpoly_eq_prod A (fun i => a (p i)) hp
  refine ⟨s, ?_⟩
  apply Equiv.ext
  intro i
  apply ha
  exact (schurOrderingPermutation_spec a ha hpoly s i).symm.trans (hs i)

/-- Exact permutation indexing of Schur frames modulo diagonal phases. -/
def schurPhaseClassesEquivPerm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (a : Fin n → ℂ) (ha : Function.Injective a)
    (hpoly : A.charpoly = ∏ i, (X - Polynomial.C (a i))) :
    Quotient (schurPhaseSetoid A) ≃ Equiv.Perm (Fin n) := by
  let f : Quotient (schurPhaseSetoid A) → Equiv.Perm (Fin n) := Quotient.lift
    (schurOrderingPermutation a ha hpoly)
    (fun s t h => (schurOrderingPermutation_eq_iff a ha hpoly s t).mpr (fun i => congrFun h i))
  apply Equiv.ofBijective f
  constructor
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro s t h
    apply Quotient.sound
    change (fun i => s.triangular i i) = (fun i => t.triangular i i)
    funext i
    exact (schurOrderingPermutation_eq_iff a ha hpoly s t).mp h i
  · intro p
    obtain ⟨s, hs⟩ := schurOrderingPermutation_surjective a ha hpoly p
    exact ⟨Quotient.mk _ s, hs⟩

/-- The finite algebraic number of simple-spectrum Schur phase classes is exactly `n!`.
This is a cardinality statement, not a measure or integration formula. -/
theorem nat_card_schurPhaseClasses {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (a : Fin n → ℂ) (ha : Function.Injective a)
    (hpoly : A.charpoly = ∏ i, (X - Polynomial.C (a i))) :
    Nat.card (Quotient (schurPhaseSetoid A)) = n.factorial := by
  rw [Nat.card_congr (schurPhaseClassesEquivPerm a ha hpoly), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

end HeatFlow
