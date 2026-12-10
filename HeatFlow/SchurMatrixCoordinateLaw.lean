module

public import HeatFlow.SchurCoordinateVolume
public import HeatFlow.EllipticSimpleSpectrum

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace HeatFlow

/-- The measurable form of the linear splitting of all matrix entries. -/
def schurMatrixMeasurableEquiv (N : Size) : Mat N ≃ᵐ SchurCoordinates (N : ℕ) :=
  (((schurMatrixCoordinates (n := (N : ℕ))).restrictScalars ℝ).toContinuousLinearEquiv).toHomeomorph.toMeasurableEquiv

/-- The density of the actual matrix law in fixed lower/upper coordinates. -/
theorem finiteEllipticGaussianLaw_map_schurMatrixMeasurableEquiv (N : Size) (v : ℝ) (c : ℂ)
    (hc : ‖c‖ < v) :
    (finiteEllipticGaussianLaw N v c).map (schurMatrixMeasurableEquiv N) =
      volume.withDensity (fun x =>
        ENNReal.ofReal (ellipticMatrixDensity N v c ((schurMatrixMeasurableEquiv N).symm x))) := by
  rw [finiteEllipticGaussianLaw_eq_withDensity_matrix N v c hc,
    OV.MatrixModel.map_withDensity_equiv _ _ (continuous_ellipticMatrixDensity N v c).measurable.ennreal_ofReal]
  congr 1
  exact (measurePreserving_schurMatrixCoordinates N).map_eq

/-- A split-coordinate sample almost surely represents a matrix with simple spectrum. -/
theorem ae_schurMatrixMeasurableEquiv_charpoly_roots_nodup (N : Size) (v : ℝ) (c : ℂ)
    (hc : ‖c‖ < v) :
    ∀ᵐ x ∂((finiteEllipticGaussianLaw N v c).map (schurMatrixMeasurableEquiv N)),
      ((schurMatrixMeasurableEquiv N).symm x).charpoly.roots.Nodup := by
  let e := schurMatrixMeasurableEquiv N
  change ∀ᵐ x ∂((finiteEllipticGaussianLaw N v c).map e), (e.symm x).charpoly.roots.Nodup
  refine ae_of_ae_map (p := fun A : Mat N => A.charpoly.roots.Nodup)
    e.symm.measurable.aemeasurable ?_
  rw [Measure.map_map e.symm.measurable e.measurable]
  have he : (e.symm : SchurCoordinates (N : ℕ) → Mat N) ∘ e = id :=
    funext e.symm_apply_apply
  rw [he, Measure.map_id]
  exact ae_charpoly_roots_nodup_finiteEllipticGaussianLaw N v c hc

end HeatFlow
