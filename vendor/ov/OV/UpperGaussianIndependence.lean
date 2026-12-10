module

public import OV.IndependentBlocks

/-! # Independence of upper-triangular Hermitian Gaussian entries -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

abbrev UpperIndex (N : ℕ) := {p : Fin N × Fin N // p.1 ≤ p.2}
abbrev RawBlock {N : ℕ} (p : UpperIndex N) :=
  {q : Fin N × Fin N // q = p.val ∨ q = p.val.swap}

theorem upperIndex_eq_of_swap {N : ℕ} (p q : UpperIndex N)
    (h : p.val = q.val ∨ p.val = q.val.swap) : p = q := by
  apply Subtype.ext
  rcases h with h | h
  · exact h
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hp := p.property
    have hq := q.property
    apply Prod.ext <;> dsimp at h1 h2 ⊢ <;> omega

theorem rawBlock_injective (N : ℕ) :
    Function.Injective (fun p : (p : UpperIndex N) × RawBlock p => p.2.val) := by
  rintro ⟨p, x⟩ ⟨q, y⟩ h
  have hpq : p.val = q.val ∨ p.val = q.val.swap := by
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · exact Or.inl (hx.symm.trans (h.trans hy))
    · exact Or.inr (hx.symm.trans (h.trans hy))
    · have hh := congrArg Prod.swap (hx.symm.trans (h.trans hy))
      exact Or.inr (by simpa using hh)
    · have hh := congrArg Prod.swap (hx.symm.trans (h.trans hy))
      exact Or.inl (by simpa using hh)
  have he := upperIndex_eq_of_swap p q hpq
  subst q
  have hxy : x = y := Subtype.ext h
  subst y
  rfl

theorem gaussianHermitian_upper_raw_independent (N : ℕ) :
    iIndepFun (fun (p : UpperIndex N) (A : Matrix (Fin N) (Fin N) ℂ) =>
      (hermitianPart A).val p.val.1 p.val.2) (isotropicGaussianMatrixLaw N) := by
  let X : (p : UpperIndex N) → RawBlock p → Matrix (Fin N) (Fin N) ℂ → ℂ :=
    fun _ q A => A q.val.2 q.val.1
  have hx : iIndepFun (fun (p : (p : UpperIndex N) × RawBlock p) A => X p.1 p.2 A)
      (isotropicGaussianMatrixLaw N) :=
    (isotropicGaussianMatrixLaw_entries_independent N).precomp (rawBlock_injective N)
  have hgroup := OV.Series.iIndepFun_curry (isotropicGaussianMatrixLaw N) X
    (fun _ q => measurable_matrixEntry q.val.2 q.val.1) hx
  let f : (p : UpperIndex N) → (RawBlock p → ℂ) → ℂ := fun p v =>
    (2 : ℝ)⁻¹ • (v ⟨p.val.swap, Or.inr rfl⟩ + star (v ⟨p.val, Or.inl rfl⟩))
  have hf (p : UpperIndex N) : Measurable (f p) := by dsimp [f]; fun_prop
  have hc := hgroup.comp f hf
  have he : (fun p => f p ∘ (fun A q => X p q A)) =
      (fun (p : UpperIndex N) (A : Matrix (Fin N) (Fin N) ℂ) =>
        (hermitianPart A).val p.val.1 p.val.2) := by
    funext p A
    simp [f, X, hermitianPart, Matrix.star_apply, Complex.real_smul]
  rw [he] at hc
  exact hc

theorem gaussianHermitian_upper_independent (N : ℕ) :
    iIndepFun (fun (p : UpperIndex N) (A : Hermitian N) => A.val p.val.1 p.val.2)
      (gaussianHermitianLaw N) := by
  let F : UpperIndex N → Hermitian N → ℂ := fun p A => A.val p.val.1 p.val.2
  have hm (p : UpperIndex N) : Measurable (F p) :=
    (measurable_matrixEntry p.val.1 p.val.2).comp measurable_subtype_coe
  apply (iIndepFun_iff_map_fun_eq_pi_map (f := F) (fun p => (hm p).aemeasurable)).mpr
  change (gaussianHermitianLaw N).map (fun A p => F p A) = _
  rw [gaussianHermitianLaw, Measure.map_map (Measurable.of_eval hm) (measurable_hermitianPart N)]
  have hi := (gaussianHermitian_upper_raw_independent N).map_fun_eq_pi_map
    (fun (p : UpperIndex N) => ((measurable_matrixEntry p.val.1 p.val.2).comp
      (measurable_subtype_coe.comp (measurable_hermitianPart N))).aemeasurable)
  change (isotropicGaussianMatrixLaw N).map
    (fun (A : Matrix (Fin N) (Fin N) ℂ) (p : UpperIndex N) =>
      (hermitianPart A).val p.val.1 p.val.2) = _ at hi
  change (isotropicGaussianMatrixLaw N).map
    (fun (A : Matrix (Fin N) (Fin N) ℂ) (p : UpperIndex N) =>
      (hermitianPart A).val p.val.1 p.val.2) =
    Measure.pi (fun p : UpperIndex N =>
      ((isotropicGaussianMatrixLaw N).map hermitianPart).map (F p))
  rw [hi]
  congr 1
  funext p
  rw [Measure.map_map (hm p) (measurable_hermitianPart N)]
  rfl

end OV.MatrixModel
