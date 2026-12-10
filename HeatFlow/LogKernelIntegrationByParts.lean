module

public import HeatFlow.LogKernelDifferential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Tactic.Linarith

/-! Slice integration by parts for the actual planar logarithmic kernel. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter TopologicalSpace
open scoped Topology Distributions

namespace HeatFlow

def testDx (φ : PlaneTestFunction) : PlaneTestFunction := TestFunction.lineDerivCLM ℝ (1 : ℂ) φ
def testDy (φ : PlaneTestFunction) : PlaneTestFunction := TestFunction.lineDerivCLM ℝ Complex.I φ

private theorem hasDerivAt_horizontal (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (⟨t,y⟩ : ℂ)) 1 x := by
  have hh := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
  convert hh using 1
  · funext t; apply Complex.ext <;> simp
  · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]

private theorem hasDerivAt_vertical (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (⟨x,t⟩ : ℂ)) Complex.I y := by
  have hh := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
  convert hh using 1
  · funext t; apply Complex.ext <;> simp
  · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]

/-- Horizontal restrictions of actual smooth test functions have their literal test derivative. -/
theorem hasDerivAt_test_horizontal (φ : PlaneTestFunction) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => φ (⟨t,y⟩ : ℂ)) (testDx φ (⟨x,y⟩ : ℂ)) x := by
  have hd : Differentiable ℝ (φ : ℂ → ℝ) := φ.contDiff.differentiable (by simp)
  have hh := (hd (⟨x,y⟩ : ℂ)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_horizontal x y)
  change HasDerivAt (fun t : ℝ => φ (⟨t,y⟩ : ℂ))
    ((TestFunction.lineDerivCLM ℝ (1 : ℂ) φ) (⟨x,y⟩ : ℂ)) x
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp), (hd _).lineDeriv_eq_fderiv]
  exact hh

/-- Vertical restrictions of actual smooth test functions have their literal test derivative. -/
theorem hasDerivAt_test_vertical (φ : PlaneTestFunction) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => φ (⟨x,t⟩ : ℂ)) (testDy φ (⟨x,y⟩ : ℂ)) y := by
  have hd : Differentiable ℝ (φ : ℂ → ℝ) := φ.contDiff.differentiable (by simp)
  have hh := (hd (⟨x,y⟩ : ℂ)).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_vertical x y)
  change HasDerivAt (fun t : ℝ => φ (⟨x,t⟩ : ℂ))
    ((TestFunction.lineDerivCLM ℝ Complex.I φ) (⟨x,y⟩ : ℂ)) y
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp), (hd _).lineDeriv_eq_fderiv]
  exact hh

private theorem integrable_complex_pair {f : ℂ → ℝ} (hf : Integrable f volume) :
    Integrable (fun p : ℝ × ℝ => f (⟨p.1,p.2⟩ : ℂ)) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact ((Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hf

private theorem integral_complex_eq_pair (f : ℂ → ℝ) :
    (∫ z : ℂ, f z) = ∫ p : ℝ × ℝ, f (⟨p.1,p.2⟩ : ℂ) ∂volume.prod volume := by
  rw [← Measure.volume_eq_prod]
  exact ((Complex.volume_preserving_equiv_real_prod.symm).integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding f).symm

/-- Actual weak horizontal derivative of log norm. The singular horizontal slice has measure zero. -/
theorem integral_log_norm_mul_testDx (φ : PlaneTestFunction) :
    (∫ z : ℂ, Real.log ‖z‖ * testDx φ z) = - ∫ z : ℂ, logGradientRe z * φ z := by
  have hF0 : Integrable (fun z : ℂ => Real.log ‖z‖ * testDx φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      (testDx φ).integrable_smul (locallyIntegrable_log_norm_complex.locallyIntegrableOn _)
  have hG0 : Integrable (fun z : ℂ => logGradientRe z * φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      φ.integrable_smul (locallyIntegrable_logGradientRe.locallyIntegrableOn _)
  have hH0 : Integrable (fun z : ℂ => Real.log ‖z‖ * φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      φ.integrable_smul (locallyIntegrable_log_norm_complex.locallyIntegrableOn _)
  have hF := integrable_complex_pair hF0
  have hG := integrable_complex_pair hG0
  have hH := integrable_complex_pair hH0
  have hslice : ∀ᵐ y : ℝ ∂volume,
      (∫ x : ℝ, Real.log ‖(⟨x,y⟩ : ℂ)‖ * testDx φ (⟨x,y⟩ : ℂ)) =
        - ∫ x : ℝ, logGradientRe (⟨x,y⟩ : ℂ) * φ (⟨x,y⟩ : ℂ) := by
    filter_upwards [hF.prod_left_ae, hG.prod_left_ae, hH.prod_left_ae,
      (volume : Measure ℝ).ae_ne 0] with y hFy hGy hHy hy
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => hasDerivAt_log_norm_horizontal x y hy)
      (fun x _ => hasDerivAt_test_horizontal φ x y) hFy hGy hHy
  calc
    _ = ∫ y : ℝ, ∫ x : ℝ, Real.log ‖(⟨x,y⟩ : ℂ)‖ * testDx φ (⟨x,y⟩ : ℂ) := by
      rw [integral_complex_eq_pair, integral_prod_symm _ hF]
    _ = ∫ y : ℝ, -(∫ x : ℝ, logGradientRe (⟨x,y⟩ : ℂ) * φ (⟨x,y⟩ : ℂ)) := integral_congr_ae hslice
    _ = - ∫ z : ℂ, logGradientRe z * φ z := by
      rw [integral_neg, integral_complex_eq_pair, integral_prod_symm _ hG]

/-- Actual weak vertical derivative of log norm. The singular vertical slice has measure zero. -/
theorem integral_log_norm_mul_testDy (φ : PlaneTestFunction) :
    (∫ z : ℂ, Real.log ‖z‖ * testDy φ z) = - ∫ z : ℂ, logGradientIm z * φ z := by
  have hF0 : Integrable (fun z : ℂ => Real.log ‖z‖ * testDy φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      (testDy φ).integrable_smul (locallyIntegrable_log_norm_complex.locallyIntegrableOn _)
  have hG0 : Integrable (fun z : ℂ => logGradientIm z * φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      φ.integrable_smul (locallyIntegrable_logGradientIm.locallyIntegrableOn _)
  have hH0 : Integrable (fun z : ℂ => Real.log ‖z‖ * φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      φ.integrable_smul (locallyIntegrable_log_norm_complex.locallyIntegrableOn _)
  have hF := integrable_complex_pair hF0
  have hG := integrable_complex_pair hG0
  have hH := integrable_complex_pair hH0
  have hslice : ∀ᵐ x : ℝ ∂volume,
      (∫ y : ℝ, Real.log ‖(⟨x,y⟩ : ℂ)‖ * testDy φ (⟨x,y⟩ : ℂ)) =
        - ∫ y : ℝ, logGradientIm (⟨x,y⟩ : ℂ) * φ (⟨x,y⟩ : ℂ) := by
    filter_upwards [hF.prod_right_ae, hG.prod_right_ae, hH.prod_right_ae,
      (volume : Measure ℝ).ae_ne 0] with x hFx hGx hHx hx
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun y _ => hasDerivAt_log_norm_vertical x y hx)
      (fun y _ => hasDerivAt_test_vertical φ x y) hFx hGx hHx
  calc
    _ = ∫ x : ℝ, ∫ y : ℝ, Real.log ‖(⟨x,y⟩ : ℂ)‖ * testDy φ (⟨x,y⟩ : ℂ) := by
      rw [integral_complex_eq_pair, integral_prod _ hF]
    _ = ∫ x : ℝ, -(∫ y : ℝ, logGradientIm (⟨x,y⟩ : ℂ) * φ (⟨x,y⟩ : ℂ)) := integral_congr_ae hslice
    _ = - ∫ z : ℂ, logGradientIm z * φ z := by
      rw [integral_neg, integral_complex_eq_pair, integral_prod _ hG]

end HeatFlow
