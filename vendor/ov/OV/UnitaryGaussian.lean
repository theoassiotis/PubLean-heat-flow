module

public import OV.UnitaryRows
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Complex Gaussian vectors and unitary invariance -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Module WithLp
open scoped ComplexInnerProductSpace

namespace OV.MatrixModel

theorem norm_unitary_mulVec {N : ℕ} (U : UnitaryMatrix N) (v : EuclideanSpace ℂ (Fin N)) :
    ‖(toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N))‖ = ‖v‖ := by
  have hU : star (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hi : inner ℂ (toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N))
      (toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N)) = inner ℂ v v := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, Matrix.star_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    change (star (ofLp v) ᵥ* (star (U : Matrix (Fin N) (Fin N) ℂ) *
      (U : Matrix (Fin N) (Fin N) ℂ))) ⬝ᵥ ofLp v = _
    rw [hU, Matrix.vecMul_one, dotProduct_comm]
    rfl
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have hs : ‖(toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N))‖ ^ 2 =
      ‖v‖ ^ 2 := by exact_mod_cast hi
  nlinarith [norm_nonneg v,
    norm_nonneg (toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) : EuclideanSpace ℂ (Fin N))]

/-- Multiplication by a unitary matrix as a complex linear isometric equivalence. -/
noncomputable def unitaryVectorEquiv {N : ℕ} (U : UnitaryMatrix N) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).trans
    ((Matrix.UnitaryGroup.toLinearEquiv U).trans (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm)
  norm_map' := norm_unitary_mulVec U

theorem unitaryVectorEquiv_apply {N : ℕ} (U : UnitaryMatrix N) (v : EuclideanSpace ℂ (Fin N)) :
    unitaryVectorEquiv U v = toLp 2 ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) := rfl

noncomputable def unitaryVectorRealEquiv {N : ℕ} (U : UnitaryMatrix N) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin N) where
  toLinearEquiv := (unitaryVectorEquiv U).toLinearEquiv.restrictScalars ℝ
  norm_map' := (unitaryVectorEquiv U).norm_map

/-- Standard real-isotropic Gaussian vectors in complex Euclidean space are
invariant under complex unitary transformations. -/
theorem stdGaussian_unitary_invariant {N : ℕ} (U : UnitaryMatrix N) :
    (stdGaussian (EuclideanSpace ℂ (Fin N))).map (unitaryVectorEquiv U) =
      stdGaussian (EuclideanSpace ℂ (Fin N)) :=
  stdGaussian_map (unitaryVectorRealEquiv U)

noncomputable def normalizedVector {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) := ‖v‖⁻¹ • v

theorem measurable_normalizedVector (N : ℕ) : Measurable (@normalizedVector N) :=
  measurable_norm.inv.smul measurable_id

theorem normalizedVector_unitary {N : ℕ} (U : UnitaryMatrix N)
    (v : EuclideanSpace ℂ (Fin N)) :
    normalizedVector (unitaryVectorEquiv U v) = unitaryVectorEquiv U (normalizedVector v) := by
  change ‖unitaryVectorRealEquiv U v‖⁻¹ • unitaryVectorRealEquiv U v =
    unitaryVectorRealEquiv U (‖v‖⁻¹ • v)
  rw [(unitaryVectorRealEquiv U).norm_map, map_smul]

theorem normalizedVector_norm {N : ℕ} {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0) :
    ‖normalizedVector v‖ = 1 := by
  rw [normalizedVector, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

noncomputable def normalizedGaussian (N : ℕ) : Measure (EuclideanSpace ℂ (Fin N)) :=
  (stdGaussian (EuclideanSpace ℂ (Fin N))).map normalizedVector

instance normalizedGaussian_probability (N : ℕ) : IsProbabilityMeasure (normalizedGaussian N) := by
  unfold normalizedGaussian
  infer_instance

theorem normalizedGaussian_unitary_invariant {N : ℕ} (U : UnitaryMatrix N) :
    (normalizedGaussian N).map (unitaryVectorEquiv U) = normalizedGaussian N := by
  rw [normalizedGaussian, Measure.map_map (unitaryVectorEquiv U).continuous.measurable
    (measurable_normalizedVector N)]
  have he : (unitaryVectorEquiv U) ∘ normalizedVector = normalizedVector ∘ (unitaryVectorEquiv U) := by
    funext v
    exact (normalizedVector_unitary U v).symm
  rw [he, ← Measure.map_map (measurable_normalizedVector N)
    (unitaryVectorEquiv U).continuous.measurable, stdGaussian_unitary_invariant]

/-- A nondegenerate finite-dimensional standard Gaussian avoids the origin. -/
theorem stdGaussian_ae_ne_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∀ᵐ v ∂stdGaussian E, v ≠ 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hdim : 0 < Module.finrank ℝ E := Module.finrank_pos
  let i : Fin (Module.finrank ℝ E) := ⟨0, hdim⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hz : ∀ᵐ t ∂gaussianReal 0 1, t ≠ (0 : ℝ) := by
    rw [ae_iff]
    simp
  have hcoord := (measurePreserving_eval (fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1) i).quasiMeasurePreserving.ae hz
  rw [stdGaussian]
  apply (ae_map_iff (by fun_prop : Measurable
    (fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ j, x j • b j)).aemeasurable
      (measurableSet_singleton (0 : E)).compl).mpr
  filter_upwards [hcoord] with x hx
  intro he
  have hb : (∑ j, x j • b j) = b.repr.symm (toLp 2 x) := b.sum_repr_symm _
  rw [hb] at he
  have hz' : toLp 2 x = (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    b.repr.symm.injective (by simpa using he)
  exact hx (congrArg (fun v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => v i) hz')

theorem normalizedGaussian_ae_norm_one (N : ℕ) :
    ∀ᵐ v ∂normalizedGaussian (N + 1), ‖v‖ = 1 := by
  rw [normalizedGaussian]
  apply (ae_map_iff (measurable_normalizedVector (N + 1)).aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  filter_upwards [stdGaussian_ae_ne_zero (EuclideanSpace ℂ (Fin (N + 1)))] with v hv
  exact normalizedVector_norm hv

end OV.MatrixModel
