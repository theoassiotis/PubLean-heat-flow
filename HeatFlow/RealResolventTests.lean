module

public import HeatFlow.WeakConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction Topology

namespace HeatFlow

/-- The imaginary part controls the distance to every real spectral point. -/
theorem im_le_norm_sub_ofReal (z : ℂ) (hz : 0 < z.im) (x : ℝ) :
    z.im ≤ ‖z - (x : ℂ)‖ := by
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hz] using
    Complex.abs_im_le_norm (z - (x : ℂ))

/-- The reciprocal kernel is uniformly bounded on the entire real line. -/
theorem norm_inv_sub_ofReal_le (z : ℂ) (hz : 0 < z.im) (x : ℝ) :
    ‖(z - (x : ℂ))⁻¹‖ ≤ z.im⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ hz (im_le_norm_sub_ofReal z hz x)

/-- The actual upper-half-plane Cauchy kernel is globally Lipschitz in the
real spectral coordinate, with constant `1/(Im z)²`. -/
theorem lipschitzWith_inv_sub_ofReal (z : ℂ) (hz : 0 < z.im) :
    LipschitzWith ⟨z.im⁻¹ ^ 2, by positivity⟩ (fun x : ℝ => (z - (x : ℂ))⁻¹) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hn (t : ℝ) : z - (t : ℂ) ≠ 0 :=
    norm_pos_iff.mp (hz.trans_le (im_le_norm_sub_ofReal z hz t))
  have he : (z - (x : ℂ))⁻¹ - (z - (y : ℂ))⁻¹ =
      ((z - (x : ℂ))⁻¹ * (z - (y : ℂ))⁻¹) * ((x : ℂ) - (y : ℂ)) := by
    field_simp [hn x, hn y]
    ring
  rw [dist_eq_norm, dist_eq_norm, he, norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
  change ‖(z - (x : ℂ))⁻¹‖ * ‖(z - (y : ℂ))⁻¹‖ * ‖x - y‖ ≤ z.im⁻¹ ^ 2 * ‖x - y‖
  rw [pow_two]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul (norm_inv_sub_ofReal_le z hz x) (norm_inv_sub_ofReal_le z hz y)
    (norm_nonneg _) (inv_nonneg.mpr hz.le)

/-- The bounded continuous test underlying the Cauchy transform. -/
def realResolventTest (z : ℂ) (hz : 0 < z.im) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (z - (x : ℂ))⁻¹, (lipschitzWith_inv_sub_ofReal z hz).continuous⟩
    (2 * z.im⁻¹) (fun x y => by
      rw [dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans
        (add_le_add (norm_inv_sub_ofReal_le z hz x) (norm_inv_sub_ofReal_le z hz y)))

/-- The actual Cauchy transform is the integral of the bounded test. -/
theorem cauchyTransform_eq_integral_realResolventTest (μ : Measure ℝ) (z : ℂ) (hz : 0 < z.im) :
    cauchyTransform μ z = ∫ x, realResolventTest z hz x ∂μ := rfl

/-- Weak convergence of the actual real probabilities implies convergence of
their upper-half-plane Cauchy transforms. -/
theorem Weakly.tendsto_cauchyTransform {ι : Type*} {l : Filter ι}
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Weakly l ν μ) (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun i => cauchyTransform (ν i) z) l (𝓝 (cauchyTransform μ z)) := by
  let νp (i : ι) : ProbabilityMeasure ℝ := ⟨ν i, inferInstance⟩
  let μp : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have ht := (weakly_iff_tendsto_probabilityMeasure l νp μp).mp h
  rw [cauchyTransform_eq_integral_realResolventTest μ z hz]
  simp_rw [cauchyTransform_eq_integral_realResolventTest _ z hz]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht
    (realResolventTest z hz)

end HeatFlow
