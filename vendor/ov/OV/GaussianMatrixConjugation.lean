module

public import OV.RankOneSeriesInvariance
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Isotropic Gaussian matrices under unitary conjugation

Vectorisation turns conjugation into a Kronecker unitary. This gives the
Gaussian invariance needed for the Hermitian Gaussian term in equation (8).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp Module
open scoped Kronecker ComplexInnerProductSpace

namespace OV.MatrixModel

theorem norm_unitary_mulVec_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) (v : EuclideanSpace ℂ ι) :
    ‖(toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v) : EuclideanSpace ℂ ι)‖ = ‖v‖ := by
  have hU : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  have hi : inner ℂ (toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v) : EuclideanSpace ℂ ι)
      (toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v) : EuclideanSpace ℂ ι) = inner ℂ v v := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, Matrix.star_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    change (star (ofLp v) ᵥ* (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ))) ⬝ᵥ ofLp v = _
    rw [hU, Matrix.vecMul_one, dotProduct_comm]
    rfl
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have hs : ‖(toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v) : EuclideanSpace ℂ ι)‖ ^ 2 = ‖v‖ ^ 2 := by
    exact_mod_cast hi
  nlinarith [norm_nonneg v, norm_nonneg (toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v) : EuclideanSpace ℂ ι)]

noncomputable def finiteUnitaryVectorEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearEquiv := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).trans
    ((Matrix.UnitaryGroup.toLinearEquiv U).trans (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm)
  norm_map' := norm_unitary_mulVec_finite U

noncomputable def finiteUnitaryVectorRealEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toLinearEquiv := (finiteUnitaryVectorEquiv U).toLinearEquiv.restrictScalars ℝ
  norm_map' := (finiteUnitaryVectorEquiv U).norm_map

def conjugationKronecker {N : ℕ} (U : UnitaryMatrix N) :
    unitary (Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :=
  ⟨(U : Matrix (Fin N) (Fin N) ℂ).map star ⊗ₖ (U : Matrix (Fin N) (Fin N) ℂ),
    Matrix.kronecker_mem_unitary
      (Matrix.map_star_mem_unitaryGroup_iff.mpr U.property) U.property⟩

def matrixOfVector {N : ℕ} (v : EuclideanSpace ℂ (Fin N × Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => v (j, i)

theorem measurable_matrixOfVector (N : ℕ) : Measurable (@matrixOfVector N) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (PiLp.continuous_apply 2 _ (j, i)).measurable

theorem matrixOfVector_conjugation {N : ℕ} (U : UnitaryMatrix N)
    (v : EuclideanSpace ℂ (Fin N × Fin N)) :
    matrixOfVector (finiteUnitaryVectorEquiv (conjugationKronecker U) v) =
      (U : Matrix (Fin N) (Fin N) ℂ) * matrixOfVector v * star (U : Matrix (Fin N) (Fin N) ℂ) := by
  apply Matrix.vec_bijective.injective
  change ((U : Matrix (Fin N) (Fin N) ℂ).map star ⊗ₖ (U : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
      Matrix.vec (matrixOfVector v) = _
  rw [Matrix.kronecker_mulVec_vec]
  rfl

noncomputable def isotropicGaussianMatrixLaw (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  (stdGaussian (EuclideanSpace ℂ (Fin N × Fin N))).map matrixOfVector

instance isotropicGaussianMatrixLaw_probability (N : ℕ) :
    IsProbabilityMeasure (isotropicGaussianMatrixLaw N) := by
  unfold isotropicGaussianMatrixLaw
  infer_instance

theorem isotropicGaussianMatrixLaw_conjugation {N : ℕ} (U : UnitaryMatrix N) :
    (isotropicGaussianMatrixLaw N).map
      (fun A => (U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) =
      isotropicGaussianMatrixLaw N := by
  have hG := stdGaussian_map (finiteUnitaryVectorRealEquiv (conjugationKronecker U))
  rw [isotropicGaussianMatrixLaw, Measure.map_map (by fun_prop) (measurable_matrixOfVector N)]
  have he : (fun A => (U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) ∘
      matrixOfVector = matrixOfVector ∘ finiteUnitaryVectorRealEquiv (conjugationKronecker U) := by
    funext v
    exact (matrixOfVector_conjugation U v).symm
  rw [he, ← Measure.map_map (measurable_matrixOfVector N)
    (finiteUnitaryVectorRealEquiv _).continuous.measurable, hG]

noncomputable def hermitianPart {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Hermitian N :=
  ⟨(2 : ℂ)⁻¹ • (A + star A), by
    change star ((2 : ℂ)⁻¹ • (A + star A)) = _
    rw [star_smul, star_add, star_star]
    norm_num
    rw [add_comm]⟩

theorem measurable_hermitianPart (N : ℕ) : Measurable (@hermitianPart N) := by
  apply Measurable.subtype_mk
  have hc : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => (2 : ℂ)⁻¹ • (A + star A)) := by fun_prop
  exact hc.measurable

theorem hermitianPart_conjugation {N : ℕ} (U : UnitaryMatrix N)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    hermitianPart ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) =
      conjugate U (hermitianPart A) := by
  apply Subtype.ext
  change (2 : ℂ)⁻¹ • ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ) +
    star ((U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ))) =
    (U : Matrix (Fin N) (Fin N) ℂ) * ((2 : ℂ)⁻¹ • (A + star A)) * star (U : Matrix (Fin N) (Fin N) ℂ)
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
  simp only [star_mul, star_star, mul_assoc]

/-- The Hermitian part of a real-isotropic complex Gaussian matrix. The factor
one half gives real diagonal variance one, as required in equation (8). -/
noncomputable def gaussianHermitianLaw (N : ℕ) : Measure (Hermitian N) :=
  (isotropicGaussianMatrixLaw N).map hermitianPart

instance gaussianHermitianLaw_probability (N : ℕ) : IsProbabilityMeasure (gaussianHermitianLaw N) := by
  unfold gaussianHermitianLaw
  infer_instance

theorem gaussianHermitianLaw_invariant (N : ℕ) : UnitarilyInvariant (gaussianHermitianLaw N) := by
  intro U
  have hU : Measurable (conjugate U) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  rw [gaussianHermitianLaw, Measure.map_map hU (measurable_hermitianPart N)]
  have he : conjugate U ∘ hermitianPart = hermitianPart ∘
      (fun A => (U : Matrix (Fin N) (Fin N) ℂ) * A * star (U : Matrix (Fin N) (Fin N) ℂ)) := by
    funext A
    exact (hermitianPart_conjugation U A).symm
  rw [he, ← Measure.map_map (measurable_hermitianPart N) (by fun_prop),
    isotropicGaussianMatrixLaw_conjugation]

end OV.MatrixModel
