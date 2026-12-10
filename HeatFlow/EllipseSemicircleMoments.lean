module

public import HeatFlow.SemicircleDiskProjection
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual ellipse moments collapse to the semicircle moments. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Metric Filter
open scoped Topology ENNReal

namespace HeatFlow

private theorem ellipseCLM_one_one (w : ℂ) : ellipseCLM 1 (1:ℂ) w = ((2*w.re : ℝ):ℂ) := by
  apply Complex.ext
  · simp; ring
  · simp

/-- The actual real parts of ellipse monomial moments converge to the semicircle moments. -/
theorem tendsto_ellipticMeasure_re_pow_semicircle (k : ℕ) :
    Tendsto (fun c : ℝ => ∫ z : ℂ, (z^k).re ∂ellipticMeasure 1 (c:ℂ))
      (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (∫ x : ℝ, x^k ∂semicircleMeasure 1)) := by
  have hmem : ∀ᵐ w ∂uniformClosedDisk, ‖w‖ ≤ 1 := by
    rw [uniformClosedDisk]
    exact Measure.ae_smul_measure ((ae_restrict_mem measurableSet_closedBall).mono
      (fun w hw => mem_closedBall_zero_iff.mp hw)) _
  have hD : Tendsto (fun c : ℝ => ∫ w : ℂ, ((ellipseCLM 1 (c:ℂ) w)^k).re ∂uniformClosedDisk)
      (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (∫ w : ℂ, ((ellipseCLM 1 (1:ℂ) w)^k).re ∂uniformClosedDisk)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℂ => (2:ℝ)^k)
    · exact Filter.Eventually.of_forall (fun c => (by fun_prop : Measurable
        (fun w : ℂ => ((ellipseCLM 1 (c:ℂ) w)^k).re)).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with c hc
      filter_upwards [hmem] with w hw
      have h : ‖ellipseCLM 1 (c:ℂ) w‖ ≤ 2 := by
        have hh := norm_add_le w ((c:ℂ)*star w)
        rw [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hc.1.le] at hh
        have he : ellipseCLM 1 (c:ℂ) w = w+(c:ℂ)*star w := by simp
        rw [he]
        nlinarith [norm_nonneg w,hc.2]
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) h k)
    · exact integrable_const _
    · apply ae_of_all
      intro w
      have he : (fun c : ℝ => ellipseCLM 1 (c:ℂ) w) = (fun c : ℝ => w+(c:ℂ)*star w) := by
        funext c
        simp
      have hc : Continuous (fun c : ℝ => ((ellipseCLM 1 (c:ℂ) w)^k).re) := by
        change Continuous (fun c : ℝ => ((fun c : ℝ => ellipseCLM 1 (c:ℂ) w) c)^k |>.re)
        rw [he]
        fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htarget : (∫ w : ℂ, ((ellipseCLM 1 (1:ℂ) w)^k).re ∂uniformClosedDisk) =
      ∫ x : ℝ, x^k ∂semicircleMeasure 1 := by
    rw [← uniformClosedDisk_map_double_re, integral_map (by fun_prop)
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^k)
        (uniformClosedDisk.map (fun w => 2*w.re)))]
    apply integral_congr_ae
    exact ae_of_all _ (fun w => by
      change ((ellipseCLM 1 (1:ℂ) w)^k).re = (2*w.re)^k
      rw [ellipseCLM_one_one, ← Complex.ofReal_pow, Complex.ofReal_re])
  rw [htarget] at hD
  apply hD.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hcn : ‖(c:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hc.1.le]
    exact hc.2
  rw [← uniformClosedDisk_map_ellipseCLM 1 (c:ℂ) zero_lt_one hcn,
    integral_map (ellipseCLM 1 (c:ℂ)).continuous.measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : ℂ => (z^k).re)
        (uniformClosedDisk.map (ellipseCLM 1 (c:ℂ))))]

/-- The source's positive real normalization tends to the exact semicircle moment at the closed endpoint. -/
theorem tendsto_scaled_ellipticMeasure_re_pow_semicircle (k : ℕ) :
    Tendsto (fun c : ℝ => (Real.sqrt c^k)⁻¹ *
      ∫ z : ℂ, (z^k).re ∂ellipticMeasure 1 (c:ℂ))
      (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (∫ x : ℝ, x^k ∂semicircleMeasure 1)) := by
  have hnorm : Tendsto (fun c : ℝ => (Real.sqrt c^k)⁻¹)
      (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun c : ℝ => (Real.sqrt c^k)⁻¹) 1 := by
      fun_prop (disch := norm_num)
    have hh := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo (0:ℝ) 1))
    convert hh using 1; norm_num
  simpa only [one_mul] using hnorm.mul (tendsto_ellipticMeasure_re_pow_semicircle k)

end HeatFlow
