module

public import OV.HermitianLebesgueInvariance

/-! # Adding a final row and column to a Hermitian matrix -/

@[expose] public section

open Matrix MeasureTheory

namespace OV.MatrixModel

def borderHermitian {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ) : Hermitian (N + 1) :=
  ⟨Matrix.of (fun i => Fin.lastCases (Fin.snoc (fun j => star (v j)) (t : ℂ))
    (fun i => Fin.snoc (fun j => A.val i j) (v i)) i), by
    apply Matrix.IsHermitian.ext
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, A.property.apply]⟩

@[simp] theorem borderHermitian_castSucc_castSucc {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ)
    (i j : Fin N) : (borderHermitian A v t).val i.castSucc j.castSucc = A.val i j := by simp [borderHermitian]

@[simp] theorem borderHermitian_castSucc_last {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ)
    (i : Fin N) : (borderHermitian A v t).val i.castSucc (Fin.last N) = v i := by simp [borderHermitian]

@[simp] theorem borderHermitian_last_castSucc {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ)
    (i : Fin N) : (borderHermitian A v t).val (Fin.last N) i.castSucc = star (v i) := by simp [borderHermitian]

@[simp] theorem borderHermitian_last_last {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ) :
    (borderHermitian A v t).val (Fin.last N) (Fin.last N) = (t : ℂ) := by simp [borderHermitian]

def borderCoordinates (N : ℕ) (A : Hermitian (N + 1)) : Hermitian N × ((Fin N → ℂ) × ℝ) :=
  (restrict (Nat.le_succ N) A, (fun i => A.val i.castSucc (Fin.last N), (A.val (Fin.last N) (Fin.last N)).re))

@[simp] theorem borderCoordinates_borderHermitian {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ) :
    borderCoordinates N (borderHermitian A v t) = (A, (v,t)) := by
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    exact borderHermitian_castSucc_castSucc A v t i j
  · apply Prod.ext <;> simp [borderCoordinates]

@[simp] theorem borderHermitian_borderCoordinates {N : ℕ} (A : Hermitian (N + 1)) :
    borderHermitian (borderCoordinates N A).1 (borderCoordinates N A).2.1 (borderCoordinates N A).2.2 = A := by
  apply Subtype.ext
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simpa [borderCoordinates] using hermitian_diagonal_real A (Fin.last N)
    | cast j => simpa [borderCoordinates] using A.property.apply (Fin.last N) j.castSucc
  | cast i =>
    induction j using Fin.lastCases <;> simp [borderCoordinates, restrict]
    rfl

theorem continuous_borderHermitian (N : ℕ) :
    Continuous (fun p : Hermitian N × ((Fin N → ℂ) × ℝ) => borderHermitian p.1 p.2.1 p.2.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hA : Continuous (fun p : Hermitian N × ((Fin N → ℂ) × ℝ) => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hEntry (k l : Fin N) : Continuous (fun p : Hermitian N × ((Fin N → ℂ) × ℝ) => p.1.val k l) :=
    (continuous_apply l).comp ((continuous_apply k).comp hA)
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      Fin.snoc_last, Fin.snoc_castSucc] <;> first | exact hEntry _ _ | fun_prop

theorem continuous_borderCoordinates (N : ℕ) : Continuous (borderCoordinates N) := by
  apply Continuous.prodMk
  · exact continuous_restrict (Nat.le_succ N)
  · apply Continuous.prodMk
    · apply continuous_pi
      intro i
      exact (continuous_apply (Fin.last N)).comp
        ((continuous_apply i.castSucc).comp continuous_subtype_val)
    · exact Complex.continuous_re.comp ((continuous_apply (Fin.last N)).comp
        ((continuous_apply (Fin.last N)).comp continuous_subtype_val))

def borderHomeomorph (N : ℕ) : Hermitian (N + 1) ≃ₜ Hermitian N × ((Fin N → ℂ) × ℝ) where
  toFun := borderCoordinates N
  invFun p := borderHermitian p.1 p.2.1 p.2.2
  left_inv := borderHermitian_borderCoordinates
  right_inv p := borderCoordinates_borderHermitian p.1 p.2.1 p.2.2
  continuous_toFun := continuous_borderCoordinates N
  continuous_invFun := continuous_borderHermitian N

theorem hermitianEnergy_border {N : ℕ} (A : Hermitian N) (v : Fin N → ℂ) (t : ℝ) :
    hermitianEnergy (borderHermitian A v t) = hermitianEnergy A + 2 * (∑ i, ‖v i‖^2) + t^2 := by
  rw [hermitianEnergy_eq_sum, Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, borderHermitian_castSucc_castSucc, borderHermitian_castSucc_last,
    borderHermitian_last_castSucc, borderHermitian_last_last, Finset.sum_add_distrib]
  have hs (i : Fin N) : Complex.normSq (star (v i)) = Complex.normSq (v i) := Complex.normSq_conj _
  simp only [hs]
  rw [← hermitianEnergy_eq_sum A]
  simp only [Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

end OV.MatrixModel
