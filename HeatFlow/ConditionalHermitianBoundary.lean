module

public import HeatFlow.GaussianMatrixHeatTransferGeneral
public import HeatFlow.GaussianLipschitzConcentration
public import HeatFlow.HeatCharpolyMoments

import Mathlib.Tactic.Linarith

/-! The normalized Hermitian boundary zero-limit reduction. The actual mean-law
limit, generic finite Gaussian concentration, and deterministic weighted zero
criterion are explicit hypotheses. No free-convolution or main-target theorem
is asserted here. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace HeatFlow

/-- The full finite covariance transfer identifies the actual weighted source
expectation with its canonical Hermitian boundary expectation. -/
theorem EllipticGaussian.weighted_integral_covarianceHeat_charpoly_eq_GUE
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size} {s : ℝ} {c₀ : ℂ}
    {X : Ω → Mat N} (hX : EllipticGaussian P N s c₀ X)
    (A : OV.MatrixModel.Hermitian (N : ℕ)) (μ : Measure ℝ) (z : ℂ) :
    (∫ ω, ‖(covarianceHeat N c₀ (s : ℂ) (A.val + X ω).charpoly).eval z‖ ^ 2 *
      Real.exp (-2 * ((N : ℕ) : ℝ) * logPotential μ z) ∂P) =
      weightedGUECharpolyExpectation N A s μ z := by
  rw [weightedGUECharpolyExpectation, integral_mul_const, integral_mul_const]
  congr 1
  exact hX.integral_covarianceHeat_charpoly_norm_sq_eq
    (finiteGUE_elliptic N s hX.variance_nonneg) A.val z

namespace Conditional

/-- Conditional normalized Proposition 6.2 boundary route, with three analytic
inputs: the actual deformed-GUE mean-law limit, finite Gaussian Lipschitz
concentration, and the full weighted zero-convergence criterion. All finite
moment transfer, integrability, and determinant estimates are discharged.
Different matrix sizes may have arbitrary coupling. -/
theorem ae_weakly_zeroMeasure_covarianceHeat_hermitianBoundary
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : ℝ) (c₀ : ℂ) (X : RandomMatrixSequence Ω)
    (hX : ∀ N, EllipticGaussian P N s c₀ (X N))
    (A : ∀ N : Size, OV.MatrixModel.Hermitian (N : ℕ))
    (R : ℝ) (hA : ∀ N, operatorNorm N (A N).val ^ 2 ≤ R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμcompact : IsCompact μ.support)
    (C : ℝ) (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (hmean : Weakly atTop (fun N : Size => (meanDeformedGUELaw N s (A N) : Measure ℝ)) μ)
    (hGaussian : FiniteGaussianLipschitzConcentration)
    (α : Measure ℂ) [IsProbabilityMeasure α] {K : Set ℂ}
    (hK : IsCompact K) (hsupport : α Kᶜ = 0)
    (hcriterion : WeightedZeroConvergenceCriterion α (logPotential μ) (μ.map Complex.ofReal)) :
    ∀ᵐ ω ∂P, Weakly atTop (fun N : Size => zeroMeasure N
      (covarianceHeat N c₀ (s : ℂ) ((A N).val + X N ω).charpoly)) (μ.map Complex.ofReal) := by
  have : IsProbabilityMeasure P := (hX 1).isProbabilityMeasure
  have hs : 0 ≤ s := (hX 1).variance_nonneg
  have hU : ContinuousOn (logPotential μ) K :=
    (continuous_logPotential μ hμcompact C hC hμ).continuousOn
  have hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᵐ z ∂α,
      (∫ ω, ‖(heat (Nat.succPNat n) (c₀ - (s : ℂ))
          ((A (Nat.succPNat n)).val + X (Nat.succPNat n) ω).charpoly).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * logPotential μ z) ∂P) ≤
        Real.exp (ε * (n : ℝ)) := by
    intro ε hε
    have hbound := eventually_weightedGUECharpolyExpectation_le_exp A s hs R hA μ hμcompact C hC hμ
      hmean K hK (fun N T _ z _ =>
        integral_exp_regularizedTrace_deformedFiniteGUE_of_gaussian_concentration
          hGaussian N (A N) s T hs z) (ε / 4) (by positivity)
    have hN := OrderIso.pnatIsoNat.symm.tendsto_atTop.eventually hbound
    have hmem : ∀ᵐ z ∂α, z ∈ K := by rw [ae_iff]; exact hsupport
    filter_upwards [hN, eventually_ge_atTop 1] with n hn hn1
    filter_upwards [hmem] with z hz
    have htransfer := (hX (Nat.succPNat n)).weighted_integral_covarianceHeat_charpoly_eq_GUE
      (A (Nat.succPNat n)) μ z
    change (∫ ω, ‖(covarianceHeat (Nat.succPNat n) c₀ (s : ℂ)
      ((A (Nat.succPNat n)).val + X (Nat.succPNat n) ω).charpoly).eval z‖ ^ 2 *
      Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * logPotential μ z) ∂P) ≤ _
    simp only [Nat.succPNat_coe, Nat.succ_eq_add_one] at htransfer
    apply htransfer.le.trans
    refine (hn z hz).trans ?_
    apply Real.exp_le_exp.mpr
    have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    simp only [OrderIso.pnatIsoNat_symm_apply, Nat.succPNat_coe]
    push_cast
    nlinarith
  have hae := ae_weakly_zeroMeasure_gaussian_heat_charpoly_of_pointwise_bound P α hK hsupport
    (logPotential μ) hU (μ.map Complex.ofReal) hcriterion
    (fun _ => s) (fun _ => c₀) (fun _ => c₀ - (s : ℂ))
    (fun n => (A (Nat.succPNat n)).val) (fun n => X (Nat.succPNat n))
    (fun n => hX (Nat.succPNat n)) hpoint
  filter_upwards [hae] with ω hω
  exact weakly_pnat_of_weakly_succ _ _ hω

end Conditional
end HeatFlow
