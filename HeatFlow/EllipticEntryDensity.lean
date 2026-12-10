module

public import HeatFlow.EllipticGaussianCoordinates
public import HeatFlow.GaussianEllipticDensity
public import OV.FinitePiDensity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace HeatFlow

/-- The strictly elliptic scalar density in the paper's size normalization. -/
def ellipticEntryDensity (N : Size) (v : ℝ) (c z : ℂ) : ℝ :=
  (N : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c‖ ^ 2)) *
    Real.exp (-(N : ℝ) * (v * ‖z‖ ^ 2 - (star c * z ^ 2).re) /
      (v ^ 2 - ‖c‖ ^ 2))

theorem ellipticEntryDensity_nonneg (N : Size) (v : ℝ) (c z : ℂ) :
    0 ≤ ellipticEntryDensity N v c z := by
  unfold ellipticEntryDensity
  exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (Real.exp_pos _).le

theorem continuous_ellipticEntryDensity (N : Size) (v : ℝ) (c : ℂ) :
    Continuous (ellipticEntryDensity N v c) := by
  unfold ellipticEntryDensity
  fun_prop

theorem ellipticScalarGaussian_eq_withDensity_entry (N : Size) (v : ℝ) (c : ℂ)
    (hc : ‖c‖ < v) :
    ellipticScalarGaussian (v / (N : ℝ)) (c / (N : ℂ)) =
      volume.withDensity (fun z => ENNReal.ofReal (ellipticEntryDensity N v c z)) := by
  simpa only [Measure.map_id', zero_add, sub_zero, ellipticEntryDensity] using
    ellipticScalarGaussian_translate_density_variance N v c 0 hc

theorem integrable_ellipticEntryDensity (N : Size) (v : ℝ) (c : ℂ) (hc : ‖c‖ < v) :
    Integrable (ellipticEntryDensity N v c) := by
  have hm : Measurable (fun z => ENNReal.ofReal (ellipticEntryDensity N v c z)) :=
    (continuous_ellipticEntryDensity N v c).measurable.ennreal_ofReal
  have hf : ∀ᵐ z ∂(volume : Measure ℂ), ENNReal.ofReal (ellipticEntryDensity N v c z) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hi : Integrable (fun _ : ℂ => (1 : ℝ))
      (volume.withDensity (fun z => ENNReal.ofReal (ellipticEntryDensity N v c z))) := by
    rw [← ellipticScalarGaussian_eq_withDensity_entry N v c hc]
    exact integrable_const _
  have hh := (integrable_withDensity_iff hm hf).mp hi
  simpa only [smul_eq_mul, one_mul, ENNReal.toReal_ofReal (ellipticEntryDensity_nonneg N v c _)] using hh

/-- The signed pseudocovariance before division by the size. -/
def ellipticEntrySignedParameter (N : Size) (c : ℂ) (ij : EllipticCoordinateIndex N) : ℂ :=
  if ij.1 ≤ ij.2 then c else -c

@[simp]
theorem norm_ellipticEntrySignedParameter (N : Size) (c : ℂ) (ij : EllipticCoordinateIndex N) :
    ‖ellipticEntrySignedParameter N c ij‖ = ‖c‖ := by
  unfold ellipticEntrySignedParameter
  split_ifs <;> simp

/-- Lebesgue density in the independent signed coordinates of the finite matrix law. -/
theorem ellipticCoordinateLaw_eq_withDensity (N : Size) (v : ℝ) (c : ℂ) (hc : ‖c‖ < v) :
    ellipticCoordinateLaw N v c =
      volume.withDensity (fun y => ENNReal.ofReal
        (∏ ij : EllipticCoordinateIndex N,
          ellipticEntryDensity N v (ellipticEntrySignedParameter N c ij) (y ij))) := by
  have hadm (ij : EllipticCoordinateIndex N) : ‖ellipticEntrySignedParameter N c ij‖ < v := by
    simpa using hc
  unfold ellipticCoordinateLaw ellipticProductGaussian
  change Measure.pi (fun ij : EllipticCoordinateIndex N =>
    ellipticScalarGaussian (v / (N : ℝ)) ((ellipticEntrySignedParameter N c ij) / (N : ℂ))) = _
  simp_rw [ellipticScalarGaussian_eq_withDensity_entry N v _ (hadm _)]
  exact OV.finitePi_withDensity (fun _ => volume)
    (fun ij => ellipticEntryDensity N v (ellipticEntrySignedParameter N c ij))
    (fun ij => integrable_ellipticEntryDensity N v _ (hadm ij))
    (fun ij => ellipticEntryDensity_nonneg N v _)

end HeatFlow
