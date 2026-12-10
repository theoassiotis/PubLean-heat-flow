module

public import OV.GaussianAverages

/-! # Entry laws for the invariant Hermitian Gaussian construction -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp

namespace OV.MatrixModel

theorem measurable_matrixEntry {N : ℕ} (i j : Fin N) :
    Measurable (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem measurable_matrixVec (N : ℕ) : Measurable (@Matrix.vec (Fin N) (Fin N) ℂ) :=
  Measurable.of_eval (fun p => measurable_matrixEntry p.2 p.1)

theorem isotropicGaussianMatrixLaw_vec (N : ℕ) :
    (isotropicGaussianMatrixLaw N).map Matrix.vec =
      Measure.pi (fun _ : Fin N × Fin N => stdGaussian ℂ) := by
  rw [isotropicGaussianMatrixLaw, ← stdGaussian_complex_pi_finite (Fin N × Fin N),
    Measure.map_map (measurable_matrixOfVector N) (by fun_prop),
    Measure.map_map (measurable_matrixVec N)
      ((measurable_matrixOfVector N).comp (PiLp.continuous_toLp 2 _).measurable)]
  have he : Matrix.vec ∘ (matrixOfVector ∘ toLp 2) =
      (id : (Fin N × Fin N → ℂ) → (Fin N × Fin N → ℂ)) := rfl
  rw [he, Measure.map_id]

theorem isotropicGaussianMatrixLaw_entry {N : ℕ} (i j : Fin N) :
    (isotropicGaussianMatrixLaw N).map (fun A => A i j) = stdGaussian ℂ := by
  have he : (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) =
      (fun v : Fin N × Fin N → ℂ => v (j, i)) ∘ Matrix.vec := rfl
  rw [he, ← Measure.map_map (measurable_pi_apply (j, i)) (measurable_matrixVec N), isotropicGaussianMatrixLaw_vec]
  exact (measurePreserving_eval (fun _ : Fin N × Fin N => stdGaussian ℂ) (j, i)).map_eq

theorem isotropicGaussianMatrixLaw_entries_independent (N : ℕ) :
    iIndepFun (fun (p : Fin N × Fin N) (A : Matrix (Fin N) (Fin N) ℂ) => A p.2 p.1)
      (isotropicGaussianMatrixLaw N) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (f := fun (p : Fin N × Fin N) (A : Matrix (Fin N) (Fin N) ℂ) => A p.2 p.1)
    (fun p => (measurable_matrixEntry p.2 p.1).aemeasurable)).mpr
  simp_rw [isotropicGaussianMatrixLaw_entry]
  exact isotropicGaussianMatrixLaw_vec N

theorem gaussianHermitianLaw_diagonal {N : ℕ} (i : Fin N) :
    (gaussianHermitianLaw N).map (fun A => (A.val i i).re) = gaussianReal 0 1 := by
  have hm : Measurable (fun A : Hermitian N => (A.val i i).re) :=
    Complex.continuous_re.measurable.comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply i).comp measurable_subtype_coe))
  rw [gaussianHermitianLaw, Measure.map_map hm (measurable_hermitianPart N)]
  have he : (fun A : Hermitian N => (A.val i i).re) ∘ hermitianPart =
      Complex.re ∘ (fun A : Matrix (Fin N) (Fin N) ℂ => A i i) := by
    funext A
    simp [hermitianPart, Matrix.star_apply, Complex.mul_re]
    ring
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), isotropicGaussianMatrixLaw_entry,
    stdGaussian_complex_re]

theorem gaussianHermitianLaw_offDiagonal {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    (gaussianHermitianLaw N).map (fun A => A.val i j) = standardComplexGaussian := by
  have hm : Measurable (fun A : Hermitian N => A.val i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  rw [gaussianHermitianLaw, Measure.map_map hm (measurable_hermitianPart N)]
  have hne : (j, i) ≠ (i, j) := by
    intro h
    exact hij (congrArg Prod.snd h)
  have hind := (isotropicGaussianMatrixLaw_entries_independent N).indepFun hne
  have hp : (isotropicGaussianMatrixLaw N).map
      (fun A => (A i j, A j i)) = (stdGaussian ℂ).prod (stdGaussian ℂ) := by
    rw [hind.map_prod_eq_prod_map_map (measurable_matrixEntry i j).aemeasurable
      (measurable_matrixEntry j i).aemeasurable,
      isotropicGaussianMatrixLaw_entry, isotropicGaussianMatrixLaw_entry]
  have he : (fun A : Hermitian N => A.val i j) ∘ hermitianPart =
      (fun p : ℂ × ℂ => (2 : ℝ)⁻¹ • (p.1 + star p.2)) ∘
        (fun A : Matrix (Fin N) (Fin N) ℂ => (A i j, A j i)) := by
    funext A
    simp [hermitianPart, Matrix.star_apply, Complex.real_smul]
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), hp, stdGaussian_complex_average]

end OV.MatrixModel
