module

public import HeatFlow.LogKernelIntegrationByParts
public import HeatFlow.ComplexDiskIntegral

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The planar logarithmic fundamental solution from actual weak gradients and radial integration. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Metric Filter TopologicalSpace
open scoped Topology Distributions

namespace HeatFlow

private theorem testDx_apply (φ : PlaneTestFunction) (z : ℂ) :
    testDx φ z = fderiv ℝ (φ : ℂ → ℝ) z 1 := by
  rw [testDx, TestFunction.lineDerivCLM_apply_of_le (by simp),
    ((φ.contDiff.differentiable (by simp)) z).lineDeriv_eq_fderiv]

private theorem testDy_apply (φ : PlaneTestFunction) (z : ℂ) :
    testDy φ z = fderiv ℝ (φ : ℂ → ℝ) z Complex.I := by
  rw [testDy, TestFunction.lineDerivCLM_apply_of_le (by simp),
    ((φ.contDiff.differentiable (by simp)) z).lineDeriv_eq_fderiv]

def radialTestDerivative (φ : PlaneTestFunction) (θ r : ℝ) : ℝ :=
  Real.cos θ * testDx φ (circleMap 0 r θ) + Real.sin θ * testDy φ (circleMap 0 r θ)

theorem hasDerivAt_test_radial (φ : PlaneTestFunction) (θ r : ℝ) :
    HasDerivAt (fun r : ℝ => φ (circleMap 0 r θ)) (radialTestDerivative φ θ r) r := by
  have hcircle : HasDerivAt (fun r : ℝ => circleMap 0 r θ) (Complex.exp ((θ : ℂ) * Complex.I)) r := by
    simpa only [circleMap_zero, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Complex.exp ((θ : ℂ) * Complex.I))
  have hd : Differentiable ℝ (φ : ℂ → ℝ) := φ.contDiff.differentiable (by simp)
  have hh := (hd (circleMap 0 r θ)).hasFDerivAt.comp_hasDerivAt r hcircle
  have hv : Complex.exp ((θ : ℂ) * Complex.I) =
      Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    simp [Complex.exp_mul_I, Complex.real_smul]
  convert hh using 1
  · rfl
  · rw [hv, map_add, map_smul, map_smul]
    simp only [radialTestDerivative, testDx_apply, testDy_apply, smul_eq_mul]

private theorem radial_gradient_identity (φ : PlaneTestFunction) (θ r : ℝ) (hr : 0 < r) :
    r * (logGradientRe (circleMap 0 r θ) * testDx φ (circleMap 0 r θ) +
      logGradientIm (circleMap 0 r θ) * testDy φ (circleMap 0 r θ)) = radialTestDerivative φ θ r := by
  have hv : Complex.exp ((θ : ℂ) * Complex.I) =
      Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    simp [Complex.exp_mul_I, Complex.real_smul]
  have hre : (circleMap 0 r θ).re = r * Real.cos θ := by
    rw [circleMap_zero, hv]
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero]
  have him : (circleMap 0 r θ).im = r * Real.sin θ := by
    rw [circleMap_zero, hv]
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero]
  simp only [logGradientRe, logGradientIm, norm_circleMap_zero, abs_of_pos hr, hre, him,
    radialTestDerivative]
  field_simp

private theorem integral_radial_testDerivative (φ : PlaneTestFunction) (θ R : ℝ) (hR : 0 < R)
    (hφR : φ (circleMap 0 R θ) = 0) :
    (∫ r in Ioo 0 R, radialTestDerivative φ θ r) = -φ 0 := by
  have hcont : Continuous (fun r : ℝ => radialTestDerivative φ θ r) := by
    unfold radialTestDerivative
    fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_test_radial φ θ r) (hcont.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo] at hh
  simpa only [hφR, circleMap_zero_radius, Function.const_apply, zero_sub] using hh

def logGradientTestPairing (φ : PlaneTestFunction) (z : ℂ) : ℝ :=
  logGradientRe z * testDx φ z + logGradientIm z * testDy φ z

/-- The actual logarithmic gradient flux against a compact smooth test has total mass -2πφ(0). -/
theorem integral_logGradientTestPairing (φ : PlaneTestFunction) :
    (∫ z : ℂ, logGradientTestPairing φ z) = - (2 * Real.pi * φ 0) := by
  let F := logGradientTestPairing φ
  have hc : HasCompactSupport F := by
    change HasCompactSupport (logGradientRe * (testDx φ : ℂ → ℝ) + logGradientIm * (testDy φ : ℂ → ℝ))
    exact (testDx φ).hasCompactSupport.mul_left.add (testDy φ).hasCompactSupport.mul_left
  have hmeas : Measurable F := by
    unfold F logGradientTestPairing logGradientRe logGradientIm
    fun_prop
  have hint : Integrable F volume := by
    have hx := (testDx φ).integrable_smul (locallyIntegrable_logGradientRe.locallyIntegrableOn _)
    have hy := (testDy φ).integrable_smul (locallyIntegrable_logGradientIm.locallyIntegrableOn _)
    have hxx : Integrable (fun z : ℂ => logGradientRe z * testDx φ z) volume := by
      simpa only [smul_eq_mul, mul_comm] using hx
    have hyy : Integrable (fun z : ℂ => logGradientIm z * testDy φ z) volume := by
      simpa only [smul_eq_mul, mul_comm] using hy
    change Integrable ((fun z : ℂ => logGradientRe z * testDx φ z) +
      (fun z => logGradientIm z * testDy φ z)) volume
    exact hxx.add hyy
  have hcompact : IsCompact (tsupport F ∪ tsupport (φ : ℂ → ℝ)) := hc.union φ.hasCompactSupport
  obtain ⟨R, hRpos, hRbound⟩ := hcompact.isBounded.exists_pos_norm_lt
  have hFzero : ∀ z ∉ ball (0 : ℂ) R, F z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hzF
    exact hz (mem_ball_zero_iff.mpr (hRbound z (Or.inl hzF)))
  have hφR (θ : ℝ) : φ (circleMap 0 R θ) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    have hh := hRbound (circleMap 0 R θ) (Or.inr hz)
    rw [norm_circleMap_zero, abs_of_pos hRpos] at hh
    exact lt_irrefl R hh
  have hpolar := (integrable_polar_pullback hmeas hint).mono_set
    (show Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target from fun p hp => ⟨hp.1.1, hp.2⟩)
  have hjoint : IntegrableOn (fun p : ℝ × ℝ => p.1 * F (circleMap 0 p.1 p.2))
      (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    apply hpolar.congr_fun _ (measurableSet_Ioo.prod measurableSet_Ioo)
    rintro ⟨r,θ⟩ _
    change r * F (Complex.polarCoord.symm (r,θ)) = r * F (circleMap 0 r θ)
    rw [complex_polar_symm_eq_circleMap]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hjoint
  have hradial (θ : ℝ) : (∫ r in Ioo 0 R, r * F (circleMap 0 r θ)) = -φ 0 := by
    calc
      _ = ∫ r in Ioo 0 R, radialTestDerivative φ θ r := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        exact radial_gradient_identity φ θ r hr.1
      _ = _ := integral_radial_testDerivative φ θ R hRpos (hφR θ)
  calc
    _ = ∫ z in ball (0 : ℂ) R, F z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hFzero).symm
    _ = ∫ r in Ioo 0 R, 2 * Real.pi * r * circleAverage F 0 r :=
      integral_ball_zero_eq_circleAverage hmeas hint.integrableOn
    _ = ∫ r in Ioo 0 R, ∫ θ in Ioo (-Real.pi) Real.pi, r * F (circleMap 0 r θ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r _
      change 2 * Real.pi * r * circleAverage F 0 r = ∫ θ in Ioo (-Real.pi) Real.pi, r * F (circleMap 0 r θ)
      rw [integral_const_mul, integral_angle_eq_circleAverage]
      ring
    _ = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioo 0 R, r * F (circleMap 0 r θ) :=
      integral_integral_swap hjoint
    _ = ∫ θ in Ioo (-Real.pi) Real.pi, -φ 0 := by simp only [hradial]
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring

/-- The canonical planar test Laplacian is the sum of the two coordinate second derivatives. -/
theorem planeTestLaplacian_eq_testDx_testDy (φ : PlaneTestFunction) :
    planeTestLaplacian φ = testDx (testDx φ) + testDy (testDy φ) := by
  rw [planeTestLaplacian, LineDeriv.laplacianCLM_eq_sum Complex.orthonormalBasisOneI]
  simp [testDx, testDy]
  rfl

/-- The logarithmic kernel has the exact weak Laplacian mass 2π at the origin. -/
theorem integral_log_norm_planeTestLaplacian_zero (φ : PlaneTestFunction) :
    (∫ z : ℂ, (planeTestLaplacian φ) z * Real.log ‖z‖) = 2 * Real.pi * φ 0 := by
  have hlog (ψ : PlaneTestFunction) : Integrable (fun z : ℂ => Real.log ‖z‖ * ψ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      ψ.integrable_smul (locallyIntegrable_log_norm_complex.locallyIntegrableOn _)
  have hx : Integrable (fun z : ℂ => logGradientRe z * testDx φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      (testDx φ).integrable_smul (locallyIntegrable_logGradientRe.locallyIntegrableOn _)
  have hy : Integrable (fun z : ℂ => logGradientIm z * testDy φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      (testDy φ).integrable_smul (locallyIntegrable_logGradientIm.locallyIntegrableOn _)
  calc
    _ = (∫ z : ℂ, Real.log ‖z‖ * testDx (testDx φ) z) +
        ∫ z : ℂ, Real.log ‖z‖ * testDy (testDy φ) z := by
      rw [← integral_add (hlog _) (hlog _)]
      apply integral_congr_ae
      apply ae_of_all
      intro z
      rw [planeTestLaplacian_eq_testDx_testDy]
      change (testDx (testDx φ) z + testDy (testDy φ) z) * Real.log ‖z‖ = _
      ring
    _ = -(∫ z : ℂ, logGradientTestPairing φ z) := by
      rw [integral_log_norm_mul_testDx, integral_log_norm_mul_testDy]
      change -(∫ z : ℂ, logGradientRe z * testDx φ z) -
        (∫ z : ℂ, logGradientIm z * testDy φ z) =
        -(∫ z : ℂ, logGradientRe z * testDx φ z + logGradientIm z * testDy φ z)
      rw [integral_add hx hy]
      ring
    _ = _ := by rw [integral_logGradientTestPairing]; ring

/-- Translation preserves the actual space of compactly supported smooth plane tests. -/
def translatePlaneTest (w : ℂ) (φ : PlaneTestFunction) : PlaneTestFunction where
  toFun z := φ (z + w)
  contDiff' := φ.contDiff.comp (contDiff_id.add contDiff_const)
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight w)
  tsupport_subset' := Set.subset_univ _

private theorem fderiv_translatePlaneTest (w : ℂ) (φ : PlaneTestFunction) (z : ℂ) :
    fderiv ℝ (translatePlaneTest w φ : ℂ → ℝ) z = fderiv ℝ (φ : ℂ → ℝ) (z + w) := by
  have hd : Differentiable ℝ (φ : ℂ → ℝ) := φ.contDiff.differentiable (by simp)
  have hh : HasFDerivAt (translatePlaneTest w φ : ℂ → ℝ) (fderiv ℝ (φ : ℂ → ℝ) (z + w)) z := by
    convert (hd (z + w)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const w) using 1
    · rfl
    · simp
  exact hh.fderiv

theorem testDx_translatePlaneTest (w : ℂ) (φ : PlaneTestFunction) :
    testDx (translatePlaneTest w φ) = translatePlaneTest w (testDx φ) := by
  ext z
  change testDx (translatePlaneTest w φ) z = testDx φ (z + w)
  rw [testDx_apply, testDx_apply, fderiv_translatePlaneTest]

theorem testDy_translatePlaneTest (w : ℂ) (φ : PlaneTestFunction) :
    testDy (translatePlaneTest w φ) = translatePlaneTest w (testDy φ) := by
  ext z
  change testDy (translatePlaneTest w φ) z = testDy φ (z + w)
  rw [testDy_apply, testDy_apply, fderiv_translatePlaneTest]

theorem planeTestLaplacian_translatePlaneTest (w : ℂ) (φ : PlaneTestFunction) :
    planeTestLaplacian (translatePlaneTest w φ) = translatePlaneTest w (planeTestLaplacian φ) := by
  rw [planeTestLaplacian_eq_testDx_testDy, planeTestLaplacian_eq_testDx_testDy,
    testDx_translatePlaneTest, testDx_translatePlaneTest, testDy_translatePlaneTest, testDy_translatePlaneTest]
  ext z
  rfl

/-- The actual scalar logarithmic fundamental solution at every pole, in compact-test form. -/
theorem integral_log_norm_sub_planeTestLaplacian (w : ℂ) (φ : PlaneTestFunction) :
    (∫ z : ℂ, (planeTestLaplacian φ) z * Real.log ‖z - w‖) = 2 * Real.pi * φ w := by
  have hzero := integral_log_norm_planeTestLaplacian_zero (translatePlaneTest w φ)
  have hpt : (fun z : ℂ => planeTestLaplacian (translatePlaneTest w φ) z * Real.log ‖z‖) =
      (fun z : ℂ => planeTestLaplacian φ (z + w) * Real.log ‖z‖) := by
    funext z
    rw [planeTestLaplacian_translatePlaneTest]
    rfl
  rw [hpt] at hzero
  change (∫ z : ℂ, planeTestLaplacian φ (z + w) * Real.log ‖z‖) =
    2 * Real.pi * φ (0 + w) at hzero
  rw [zero_add] at hzero
  have hshift : (∫ z : ℂ, planeTestLaplacian φ (z + w) * Real.log ‖z‖) =
      ∫ z : ℂ, planeTestLaplacian φ z * Real.log ‖z - w‖ := by
    simpa only [add_sub_cancel_right] using
      (measurePreserving_add_right (volume : Measure ℂ) w).integral_comp
        (Homeomorph.addRight w).measurableEmbedding
        (fun z : ℂ => planeTestLaplacian φ z * Real.log ‖z - w‖)
  exact hshift.symm.trans hzero

/-- The scalar logarithmic fundamental-solution identity holds without an additional analytic hypothesis. -/
theorem logPoleLaplacian_identity : LogPoleLaplacianIdentity :=
  logPoleLaplacianIdentity_iff_integral.mpr integral_log_norm_sub_planeTestLaplacian

/-- Exact Eq. (21): the normalized log-polynomial's distributional Laplacian is
2π times its empirical zero measure, retaining algebraic multiplicities. -/
theorem polynomialLogDistribution_laplacian_eq_zeroMeasure
    (N : Size) {p : Polynomial ℂ} (hp : p.Monic) :
    planeDistributionLaplacian (polynomialLogDistribution N p) =
      (2 * Real.pi) • Distribution.ofFun (⊤ : Opens ℂ) (1 : ℂ → ℝ) (zeroMeasure N p) ⊤ :=
  polynomialLogDistribution_laplacian_eq_zeroMeasure_of_logPole logPoleLaplacian_identity N hp

end HeatFlow
