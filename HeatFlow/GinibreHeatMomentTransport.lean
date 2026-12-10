module

public import HeatFlow.EllipticGaussianCoordinates
public import HeatFlow.ConditionalGinibre

/-!
Actual-law transport for the finite matrix heat second moment. The coordinate
heat identity remains an explicit premise until supplied by determinant algebra.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace HeatFlow

/-- Fixed-spatial heat-characteristic-polynomial squared norms are measurable
functions of the matrix, without requiring a Gaussian law. -/
theorem measurable_heat_charpoly_norm_sq (N : Size) (t z : ℂ) :
    Measurable (fun A : Mat N => ‖(heat N t A.charpoly).eval z‖ ^ 2) := by
  have hm := (measurable_heat_charpoly_eval_prod N t (0 : Mat N) id measurable_id).comp
    (measurable_id.prodMk (measurable_const : Measurable (fun _ : Mat N => z)))
  simpa only [Function.comp_def, zero_add, id_eq] using hm.norm.pow_const 2

/-- Every measurable scalar observable of an elliptic matrix can be
integrated on the actual independent-coordinate model, including endpoints. -/
theorem EllipticGaussian.integral_eq_coordinate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ} {X : Ω → Mat N}
    (hX : EllipticGaussian P N v c X) (f : Mat N → ℝ) (hf : Measurable f) :
    (∫ ω, f (X ω) ∂P) =
      ∫ y, f (ellipticCoordinateReassembly N y) ∂ellipticCoordinateLaw N v c := by
  have heq : P.map X =
      (ellipticCoordinateLaw N v c).map (ellipticCoordinateReassembly N) :=
    hX.map_eq (ellipticCoordinateReassembly_elliptic N v c hX.norm_covariance_le)
  calc
    _ = ∫ A, f A ∂P.map X :=
      (integral_map hX.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ A, f A ∂(ellipticCoordinateLaw N v c).map (ellipticCoordinateReassembly N) := by
      rw [heq]
    _ = _ := integral_map (ellipticCoordinateReassembly N).continuous.measurable.aemeasurable
      hf.aestronglyMeasurable

/-- The exact finite heat second moment in independent coordinates. -/
def coordinateCharpolySecondMoment (N : Size) (c t z : ℂ) : ℝ :=
  ∫ y, ‖(heat N t (ellipticCoordinateReassembly N y).charpoly).eval z‖ ^ 2
    ∂ellipticCoordinateLaw N 1 c

/-- Ginibre marginal second moments transport to the zero-pseudocovariance
coordinate law, with no coupling assumption or additional analytic premise. -/
theorem Ginibre.integral_heat_charpoly_norm_sq_eq_coordinate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size} {G : Ω → Mat N}
    (hG : Ginibre P N G) (t z : ℂ) :
    (∫ ω, ‖(heat N t (G ω).charpoly).eval z‖ ^ 2 ∂P) =
      coordinateCharpolySecondMoment N 0 t z :=
  hG.toEllipticGaussian.integral_eq_coordinate _ (measurable_heat_charpoly_norm_sq N t z)

/-- The canonical normalized GUE moment is exactly its boundary coordinate law. -/
theorem GUESecondMoment_eq_coordinate (N : Size) (z : ℂ) :
    Conditional.GUESecondMoment N z = coordinateCharpolySecondMoment N 1 0 z := by
  have h := (finiteGUE_elliptic N 1 (by norm_num)).integral_eq_coordinate
    (fun A : Mat N => ‖(heat N 0 A.charpoly).eval z‖ ^ 2)
    (measurable_heat_charpoly_norm_sq N 0 z)
  simpa only [Conditional.GUESecondMoment, coordinateCharpolySecondMoment,
    heat_zero_time, Complex.ofReal_one] using h

namespace Conditional

/-- The moment transfer follows once the displayed coordinate determinant norm identity is
proved. No matrix moment-transfer theorem is asserted without this premise. -/
theorem ginibreHeatSecondMomentTransfer_of_coordinate_identity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : RandomMatrixSequence Ω)
    (hcoordinate : ∀ (N : Size) (z : ℂ),
      coordinateCharpolySecondMoment N 0 (-1) z = coordinateCharpolySecondMoment N 1 0 z) :
    GinibreHeatSecondMomentTransfer P G := by
  intro N hG z
  rw [hG.integral_heat_charpoly_norm_sq_eq_coordinate, hcoordinate,
    GUESecondMoment_eq_coordinate]

end Conditional
end HeatFlow
