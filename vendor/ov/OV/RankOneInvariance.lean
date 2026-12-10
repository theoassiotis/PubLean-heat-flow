module

public import OV.StandardGaussianVectors

/-! # Unitary covariance of centered Gaussian rank-one matrices -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp

namespace OV.MatrixModel

def finiteCenteredRankOne {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) : Hermitian N :=
  ⟨Matrix.vecMulVec (ofLp v) (star (ofLp v)) - 1, by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_sub,
      star_mul, star_star]
    rw [(Matrix.isHermitian_one : (1 : Matrix (Fin N) (Fin N) ℂ).IsHermitian).apply]⟩

theorem continuous_finiteCenteredRankOne (N : ℕ) : Continuous (@finiteCenteredRankOne N) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j).star).sub continuous_const

theorem finiteCenteredRankOne_unitary {N : ℕ} (U : UnitaryMatrix N)
    (v : EuclideanSpace ℂ (Fin N)) :
    finiteCenteredRankOne (unitaryVectorEquiv U v) = conjugate U (finiteCenteredRankOne v) := by
  apply Subtype.ext
  change Matrix.vecMulVec ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ ofLp v)
      (star ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ ofLp v)) - 1 =
    (U : Matrix (Fin N) (Fin N) ℂ) * (Matrix.vecMulVec (ofLp v) (star (ofLp v)) - 1) *
      star (U : Matrix (Fin N) (Fin N) ℂ)
  have hU := Unitary.coe_mul_star_self U
  simp only [Unitary.coe_star] at hU
  rw [mul_sub, sub_mul, Matrix.mul_one, hU,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rfl

theorem corner_centeredRankOne (N : ℕ) (v : ℕ → ℂ) :
    corner N (centeredRankOne v) = finiteCenteredRankOne (firstCoordinates N v) := by
  apply Subtype.ext
  ext i j
  change v i.val * star (v j.val) - (if i.val = j.val then 1 else 0) =
    v i.val * star (v j.val) - (1 : Matrix (Fin N) (Fin N) ℂ) i j
  simp [Matrix.one_apply, Fin.ext_iff]

theorem gaussian_rankOne_corner_invariant (N : ℕ) :
    UnitarilyInvariant (gaussianColumnLaw.map (fun v => corner N (centeredRankOne v))) := by
  have he : (fun v => corner N (centeredRankOne v)) =
      finiteCenteredRankOne ∘ firstCoordinates N := funext (corner_centeredRankOne N)
  rw [he, ← Measure.map_map (continuous_finiteCenteredRankOne N).measurable
    (measurable_firstCoordinates N), gaussianColumnLaw_firstCoordinates]
  intro U
  have hU : Measurable (conjugate U) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.map_map hU (continuous_finiteCenteredRankOne N).measurable]
  have hh : conjugate U ∘ finiteCenteredRankOne =
      finiteCenteredRankOne ∘ (unitaryVectorEquiv U) := by
    funext v
    exact (finiteCenteredRankOne_unitary U v).symm
  rw [hh, ← Measure.map_map (continuous_finiteCenteredRankOne N).measurable
    (unitaryVectorEquiv U).continuous.measurable, standardComplexVectorLaw_unitary]

end OV.MatrixModel
