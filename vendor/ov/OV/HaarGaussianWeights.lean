module

public import OV.SphereOrbit

/-! # Haar-row squared coordinates as normalized Gaussian squared coordinates -/

@[expose] public section

open Matrix MeasureTheory Set WithLp

namespace OV.MatrixModel

noncomputable def squaredCoordinates {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) : Fin N → ℝ :=
  fun i => ‖v i‖ ^ 2

theorem measurable_squaredCoordinates (N : ℕ) : Measurable (@squaredCoordinates N) :=
  Measurable.of_eval (fun i => ((PiLp.continuous_apply 2 _ i).norm.pow 2).measurable)

/-- Inversion swaps a unitary row and column, up to conjugation. Squared
moduli remove that conjugation. -/
theorem haar_row_sq_eq_column_sq (N : ℕ) (i : Fin (N + 1)) :
    (unitaryHaar (N + 1)).map (fun U => (rowWeights U i).val) =
      (unitaryHaar (N + 1)).map (fun U => squaredCoordinates (unitaryColumn i U)) := by
  have hm : Measurable (fun U : UnitaryMatrix (N + 1) => squaredCoordinates (unitaryColumn i U)) :=
    (measurable_squaredCoordinates _).comp (continuous_unitaryColumn i).measurable
  have he : (fun U : UnitaryMatrix (N + 1) => (rowWeights U i).val) =
      (fun U => squaredCoordinates (unitaryColumn i U)) ∘ Inv.inv := by
    funext U j
    change ‖(U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i j‖ ^ 2 =
      ‖((U⁻¹ : UnitaryMatrix (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) j i‖ ^ 2
    rw [← Unitary.star_eq_inv, Unitary.coe_star, Matrix.star_apply, norm_star]
  rw [he, ← Measure.map_map hm measurable_inv, Measure.map_inv_eq_self]

theorem haar_row_sq_eq_normalizedGaussian (N : ℕ) (i : Fin (N + 1)) :
    (unitaryHaar (N + 1)).map (fun U => (rowWeights U i).val) =
      (normalizedGaussian (N + 1)).map squaredCoordinates := by
  rw [haar_row_sq_eq_column_sq, normalizedGaussian_eq_haar_column N i,
    Measure.map_map (measurable_squaredCoordinates _) (continuous_unitaryColumn i).measurable]
  rfl

end OV.MatrixModel
