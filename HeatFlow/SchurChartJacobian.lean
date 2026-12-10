module

public import HeatFlow.SchurExponentialDerivative
public import HeatFlow.SchurAngularDifferential
public import HeatFlow.SchurCoordinateVolume
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator ENNReal

namespace HeatFlow

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "S" => SchurCoordinates n

/-- The Schur map with base frame Q, in the fixed split matrix coordinates. -/
def schurExponentialCoordinateMap (Q : unitary M) (p : S) : S :=
  schurMatrixCoordinates ((Q : M) * schurExponentialMap p * star (Q : M))

/-- The matrix part of changing from the moving exponential frame to the
ambient frame. -/
def schurMovingConjugation (Q : unitary M) (k : SchurLowerIndex n → ℂ) :
    M →ₗ[ℝ] M :=
  ((schurMatrixTwoSidedMap (Q : M) (star (Q : M))).restrictScalars ℝ).comp
    ((schurMatrixTwoSidedMap (schurExponentialFrameMatrix k)
      (schurExponentialInverseFrameMatrix k)).restrictScalars ℝ)

theorem det_schurMovingConjugation (Q : unitary M) (k : SchurLowerIndex n → ℂ) :
    (schurMovingConjugation Q k).det = 1 := by
  have hk : schurExponentialFrameMatrix k * schurExponentialInverseFrameMatrix k = 1 := by
    change ((schurExponentialFrame k : unitary M) : M) * _ = _
    have hi : schurExponentialInverseFrameMatrix k =
        star ((schurExponentialFrame k : unitary M) : M) := by
      rw [coe_schurExponentialFrame, NormedSpace.star_exp, star_schurSkewOfLower]
      rfl
    rw [hi]
    exact Unitary.coe_mul_star_self (schurExponentialFrame k)
  have hq : (Q : M) * star (Q : M) = 1 := Unitary.coe_mul_star_self Q
  unfold schurMovingConjugation
  rw [LinearMap.det_comp, det_schurMatrixTwoSidedMap_restrictScalars_of_mul_eq_one _ _ hq,
    det_schurMatrixTwoSidedMap_restrictScalars_of_mul_eq_one _ _ hk, mul_one]

/-- The actual coordinate derivative of the Schur map. -/
def schurExponentialCoordinateDerivative (Q : unitary M) (p : S) : S →L[ℝ] S :=
  ((schurMatrixCoordinates.restrictScalars ℝ).toLinearMap.comp
    ((schurMovingConjugation Q p.1).comp
      (schurAngularDifferential (schurUpperOfCoordinates p.2)
        (schurExponentialAngularDerivative p.1).toLinearMap))).toContinuousLinearMap

theorem hasFDerivAt_schurExponentialCoordinateMap (Q : unitary M) (p : S) :
    HasFDerivAt (schurExponentialCoordinateMap Q) (schurExponentialCoordinateDerivative Q p) p := by
  let A : M →L[ℝ] S :=
    ((schurMatrixCoordinates.restrictScalars ℝ).toLinearMap.comp
      ((schurMatrixTwoSidedMap (Q : M) (star (Q : M))).restrictScalars ℝ)).toContinuousLinearMap
  have hh := A.hasFDerivAt.comp p (hasFDerivAt_schurExponentialMap p)
  convert hh using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro h
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mulLeftRight_apply, exponentialConjugationDerivative_apply]
    rfl

/-- The angular determinant is independent of the triangular entries. -/
def schurAngularJacobian (k : SchurLowerIndex n → ℂ) : ℝ :=
  |(schurAngularLowerMap (schurExponentialAngularDerivative k).toLinearMap).det|

theorem continuous_schurAngularJacobian : Continuous (schurAngularJacobian (n := n)) := by
  let L := SchurLowerIndex n → ℂ
  let f : L → L →L[ℝ] L := fun k =>
    ((schurAngularLowerMap (schurExponentialAngularDerivative k).toLinearMap)).toContinuousLinearMap
  have hf : Continuous f := by
    apply continuous_clm_apply.mpr
    intro h
    let low : M →L[ℝ] L := (schurLowerCoordinates.restrictScalars ℝ).toContinuousLinearMap
    exact low.continuous.comp (continuous_schurExponentialAngularDerivative.clm_apply continuous_const)
  exact (ContinuousLinearMap.continuous_det.comp hf).abs

theorem measurableEmbedding_schurExponentialCoordinateMap (Q : unitary M) {s : Set S}
    (hs : MeasurableSet s) (hinj : InjOn (schurExponentialCoordinateMap Q) s) :
    MeasurableEmbedding (s.domRestrict (schurExponentialCoordinateMap Q)) :=
  measurableEmbedding_of_fderivWithin hs
    (fun p _ => (hasFDerivAt_schurExponentialCoordinateMap Q p).hasFDerivWithinAt) hinj

/-- The real Jacobian has the Vandermonde square with the absolute
angular factor of the chosen exponential parametrization. -/
theorem abs_det_schurExponentialCoordinateDerivative (Q : unitary M) (p : S) :
    |(schurExponentialCoordinateDerivative Q p).det| =
      schurAngularJacobian p.1 *
        ‖(Matrix.vandermonde (fun i => schurUpperOfCoordinates p.2 i i)).det‖ ^ 2 := by
  let e : M ≃ₗ[ℝ] S := schurMatrixCoordinates.restrictScalars ℝ
  let C := schurMovingConjugation Q p.1
  let D := schurAngularDifferential (schurUpperOfCoordinates p.2)
    (schurExponentialAngularDerivative p.1).toLinearMap
  have he : e.toLinearMap.comp (C.comp D) =
      (e.toLinearMap.comp (C.comp e.symm.toLinearMap)).comp (e.toLinearMap.comp D) := by
    apply LinearMap.ext
    intro q
    change e (C (D q)) = e (C (e.symm (e (D q))))
    rw [e.symm_apply_apply]
  change |(e.toLinearMap.comp (C.comp D)).det| = _
  rw [he, LinearMap.det_comp, LinearMap.det_conj, det_schurMovingConjugation, one_mul]
  exact abs_det_schurAngularCoordinateDifferential _
    (fun i j hij => by
      change j < i at hij
      simp [schurUpperOfCoordinates_apply, not_le_of_gt hij])
    (schurExponentialAngularDerivative p.1).toLinearMap

/-- Exact Lebesgue change of variables on every measurable injective part of
the actual Schur exponential map. The global atlas is a separate input to its use. -/
theorem lintegral_image_schurExponentialCoordinateMap (Q : unitary M) {s : Set S}
    (hs : MeasurableSet s) (hinj : InjOn (schurExponentialCoordinateMap Q) s)
    (g : S → ℝ≥0∞) :
    (∫⁻ y in schurExponentialCoordinateMap Q '' s, g y) =
      ∫⁻ p in s, ENNReal.ofReal
        (schurAngularJacobian p.1 *
          ‖(Matrix.vandermonde (fun i => schurUpperOfCoordinates p.2 i i)).det‖ ^ 2) *
        g (schurExponentialCoordinateMap Q p) := by
  let _ : (volume : Measure S).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (SchurLowerIndex n → ℂ)) (volume : Measure (SchurUpperIndex n → ℂ))
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure S) hs
    (fun p _ => (hasFDerivAt_schurExponentialCoordinateMap Q p).hasFDerivWithinAt) hinj]
  simp only [abs_det_schurExponentialCoordinateDerivative]

end HeatFlow
