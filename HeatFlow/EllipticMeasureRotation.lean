module

public import HeatFlow.EllipticMeasureScaling
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory

namespace HeatFlow

private theorem unit_mul_star (u : ℂ) (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  norm_num

/-- Real-linear isometric rotation by an actual complex unit phase. -/
def unitPhaseRotation (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := star u * z
  left_inv z := by
    change star u * (u * z) = z
    rw [← mul_assoc, mul_comm (star u) u, unit_mul_star u hu, one_mul]
  right_inv z := by
    change u * (star u * z) = z
    rw [← mul_assoc, unit_mul_star u hu, one_mul]
  map_add' := mul_add u
  map_smul' a z := by
    change u * ((a : ℂ) * z) = (a : ℂ) * (u * z)
    ring
  norm_map' z := by
    change ‖u * z‖ = ‖z‖
    rw [norm_mul, hu, one_mul]

/-- The normalized closed disk uses rotation-invariant canonical complex volume. -/
theorem uniformClosedDisk_map_unitPhase (u : ℂ) (hu : ‖u‖ = 1) :
    uniformClosedDisk.map (fun z => u * z) = uniformClosedDisk := by
  let e := unitPhaseRotation u hu
  have hm : Measurable (fun z : ℂ => u * z) := by fun_prop
  have hpre : (fun z : ℂ => u * z) ⁻¹' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
    ext z
    simp [Metric.mem_closedBall, hu]
  have he : (e : ℂ → ℂ) = (fun z => u * z) := rfl
  have hv : (volume : Measure ℂ).map (fun z => u * z) = volume := by
    rw [← he]
    exact e.measurePreserving.map_eq
  have hres : (volume.restrict (Metric.closedBall (0 : ℂ) 1)).map (fun z => u * z) =
      volume.restrict (Metric.closedBall (0 : ℂ) 1) := by
    calc
      _ = (volume.restrict ((fun z : ℂ => u * z) ⁻¹' Metric.closedBall 0 1)).map
          (fun z => u * z) := by rw [hpre]
      _ = ((volume : Measure ℂ).map (fun z => u * z)).restrict (Metric.closedBall 0 1) :=
        (Measure.restrict_map hm Metric.isClosed_closedBall.measurableSet).symm
      _ = _ := by rw [hv]
  rw [uniformClosedDisk, Measure.map_smul _ hm.aemeasurable, hres]

/-- A unit complex rotation squares the ellipse covariance phase. -/
theorem ellipseCLM_unitPhase (S : ℝ) (c u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) :
    ellipseCLM S (u ^ 2 * c) (u * z) = u * ellipseCLM S c z := by
  have hpow : u ^ 2 * star u = u := by
    calc
      _ = u * (u * star u) := by ring
      _ = u := by rw [unit_mul_star u hu, mul_one]
  calc
    _ = (Real.sqrt S : ℂ) * u * z +
        (u ^ 2 * star u) * (c / (Real.sqrt S : ℂ) * star z) := by
      simp only [ellipseCLM_apply, star_mul, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [hpow, ellipseCLM_apply]
      ring

/-- The limiting planar density has the same unit-phase covariance law
as the finite Gaussian matrices. Both measures stay in the strict planar domain. -/
theorem ellipticMeasure_unitPhase (S : ℝ) (c : ℂ) (hS : 0 < S) (hc : ‖c‖ < S)
    (u : ℂ) (hu : ‖u‖ = 1) :
    (ellipticMeasure S c).map (fun z => u * z) = ellipticMeasure S (u ^ 2 * c) := by
  have hc' : ‖u ^ 2 * c‖ < S := by simpa only [norm_mul, norm_pow, hu, one_pow, one_mul] using hc
  rw [← uniformClosedDisk_map_ellipseCLM S c hS hc,
    ← uniformClosedDisk_map_ellipseCLM S (u ^ 2 * c) hS hc',
    Measure.map_map (by fun_prop) (ellipseCLM S c).continuous.measurable]
  conv_rhs => rw [← uniformClosedDisk_map_unitPhase u hu]
  rw [Measure.map_map (ellipseCLM S (u ^ 2 * c)).continuous.measurable (by fun_prop)]
  congr 1
  funext z
  exact (ellipseCLM_unitPhase S c u hu z).symm

end HeatFlow
