module

public import HeatFlow.GaussianEllipticDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace HeatFlow

/-- The exact real-linear map in the paper's support ellipse. -/
def ellipseCLM (S : ℝ) (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (Real.sqrt S : ℂ) • ContinuousLinearMap.id ℝ ℂ +
    (c / (Real.sqrt S : ℂ)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp] theorem ellipseCLM_apply (S : ℝ) (c z : ℂ) :
    ellipseCLM S c z = (Real.sqrt S : ℂ) * z + c / (Real.sqrt S : ℂ) * star z := rfl

theorem ellipse_eq_image_closedBall (S : ℝ) (c : ℂ) :
    ellipse S c = ellipseCLM S c '' Metric.closedBall 0 1 := by
  ext z
  simp only [ellipse, mem_ofPred_eq, mem_image, Metric.mem_closedBall, dist_zero_right,
    ellipseCLM_apply]
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨w, hw, he.symm⟩
  · rintro ⟨w, hw, he⟩
    exact ⟨w, hw, he.symm⟩

theorem isCompact_ellipse (S : ℝ) (c : ℂ) : IsCompact (ellipse S c) := by
  rw [ellipse_eq_image_closedBall]
  exact (isCompact_closedBall (0 : ℂ) 1).image (ellipseCLM S c).continuous

theorem ellipseCLM_det (S : ℝ) (c : ℂ) (hS : 0 < S) :
    LinearMap.det (ellipseCLM S c : ℂ →ₗ[ℝ] ℂ) = (S ^ 2 - ‖c‖ ^ 2) / S := by
  have hm : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (ellipseCLM S c : ℂ →ₗ[ℝ] ℂ) =
      !![Real.sqrt S + (c / (Real.sqrt S : ℂ)).re, (c / (Real.sqrt S : ℂ)).im;
        (c / (Real.sqrt S : ℂ)).im, Real.sqrt S - (c / (Real.sqrt S : ℂ)).re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
        ellipseCLM_apply, Complex.mul_re, Complex.mul_im]; ring
  have hd : LinearMap.det (ellipseCLM S c : ℂ →ₗ[ℝ] ℂ) =
      (Real.sqrt S) ^ 2 - Complex.normSq (c / (Real.sqrt S : ℂ)) := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, hm, Matrix.det_fin_two]
    simp [Matrix.of_apply, Complex.normSq_apply]
    ring
  rw [hd, Complex.normSq_div, Complex.normSq_ofReal, ← pow_two,
    Real.sq_sqrt hS.le, Complex.normSq_eq_norm_sq]
  field_simp

theorem ellipseCLM_det_pos (S : ℝ) (c : ℂ) (hS : 0 < S) (hc : ‖c‖ < S) :
    0 < LinearMap.det (ellipseCLM S c : ℂ →ₗ[ℝ] ℂ) := by
  rw [ellipseCLM_det S c hS]
  apply div_pos _ hS
  nlinarith [norm_nonneg c]

/-- Uniform probability on the closed unit disk with the canonical complex volume. -/
def uniformClosedDisk : Measure ℂ :=
  ENNReal.ofReal Real.pi⁻¹ • volume.restrict (Metric.closedBall 0 1)

instance uniformClosedDisk_probability : IsProbabilityMeasure uniformClosedDisk where
  measure_univ := by
    simp only [uniformClosedDisk, smul_apply, Measure.restrict_apply_univ,
      Complex.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.ofReal_inv_of_pos Real.pi_pos]
    have hp : ENNReal.ofReal Real.pi = (NNReal.pi : ℝ≥0∞) := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [hp]
    apply ENNReal.inv_mul_cancel
    · rw [← hp]
      exact ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos
    · finiteness

/-- The planar density in Eq.(5) is exactly the uniform-disk pushforward. -/
theorem uniformClosedDisk_map_ellipseCLM (S : ℝ) (c : ℂ)
    (hS : 0 < S) (hc : ‖c‖ < S) :
    uniformClosedDisk.map (ellipseCLM S c) = ellipticMeasure S c := by
  let e := (ellipseCLM S c).toContinuousLinearEquivOfDetNeZero
    (ellipseCLM_det_pos S c hS hc).ne'
  have hpre : ellipseCLM S c ⁻¹' ellipse S c = Metric.closedBall 0 1 := by
    rw [ellipse_eq_image_closedBall]
    exact preimage_image_eq _ e.injective
  have hm : (volume : Measure ℂ).map (ellipseCLM S c) =
      ENNReal.ofReal (((S ^ 2 - ‖c‖ ^ 2) / S)⁻¹) • volume := by
    change (volume : Measure ℂ).map (ellipseCLM S c : ℂ →ₗ[ℝ] ℂ) = _
    have hδ : 0 < (S ^ 2 - ‖c‖ ^ 2) / S := by
      rw [← ellipseCLM_det S c hS]
      exact ellipseCLM_det_pos S c hS hc
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (ellipseCLM_det_pos S c hS hc).ne', ellipseCLM_det S c hS,
      abs_of_pos (inv_pos.mpr hδ)]
  have hr : (volume.restrict (Metric.closedBall (0 : ℂ) 1)).map (ellipseCLM S c) =
      ENNReal.ofReal (((S ^ 2 - ‖c‖ ^ 2) / S)⁻¹) • volume.restrict (ellipse S c) := by
    rw [← hpre, ← Measure.restrict_map (ellipseCLM S c).continuous.measurable
      (isCompact_ellipse S c).isClosed.measurableSet, hm, Measure.restrict_smul]
  rw [uniformClosedDisk, Measure.map_smul _ (ellipseCLM S c).continuous.measurable.aemeasurable, hr, smul_smul, ellipticMeasure]
  congr 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  congr 1
  field_simp

/-- The planar ellipse density is normalized on its intrinsic strict domain. -/
theorem ellipticMeasure_probability (S : ℝ) (c : ℂ) (hS : 0 < S) (hc : ‖c‖ < S) :
    IsProbabilityMeasure (ellipticMeasure S c) := by
  rw [← uniformClosedDisk_map_ellipseCLM S c hS hc]
  exact (Measure.isProbabilityMeasure_map_iff
    (ellipseCLM S c).continuous.measurable.aemeasurable).mpr inferInstance

theorem ellipticMeasure_compl_ellipse (S : ℝ) (c : ℂ) :
    ellipticMeasure S c (ellipse S c)ᶜ = 0 := by
  simp [ellipticMeasure, Measure.restrict_apply, (isCompact_ellipse S c).isClosed.measurableSet]

theorem support_ellipticMeasure_subset (S : ℝ) (c : ℂ) :
    (ellipticMeasure S c).support ⊆ ellipse S c :=
  (ellipticMeasure S c).support_subset_of_isClosed (isCompact_ellipse S c).isClosed
    (ellipticMeasure_compl_ellipse S c)

theorem isCompact_support_ellipticMeasure (S : ℝ) (c : ℂ) :
    IsCompact (ellipticMeasure S c).support :=
  (isCompact_ellipse S c).of_isClosed_subset (ellipticMeasure S c).isClosed_support
    (support_ellipticMeasure_subset S c)

end HeatFlow
