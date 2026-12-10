module

public import HeatFlow.LogKernelFundamental
public import HeatFlow.EllipticLogPotentialInterior
public import Mathlib.Analysis.Convolution

import Mathlib.Tactic.Ring

/-! Actual compact-test distribution identities for the planar ellipse potential. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter TopologicalSpace
open scoped Topology Convolution

namespace HeatFlow

/-- The logarithmic pole kernel against a compact smooth test is jointly integrable
under every finite compactly supported pole law. -/
theorem integrable_log_pole_test_prod
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : IsCompact μ.support)
    (ψ : PlaneTestFunction) :
    Integrable (fun p : ℂ × ℂ => ψ p.2 * Real.log ‖p.2 - p.1‖) (μ.prod volume) := by
  have hm : Measurable (fun p : ℂ × ℂ => ψ p.2 * Real.log ‖p.2 - p.1‖) :=
    (ψ.continuous.measurable.comp measurable_snd).mul
      (Real.measurable_log.comp (measurable_snd.sub measurable_fst).norm)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ (fun w => by
      simpa only [smul_eq_mul] using ψ.integrable_smul
        ((locallyIntegrable_log_norm_sub_complex w).locallyIntegrableOn _))
  · let f : ℂ → ℝ := fun z => ‖Real.log ‖z‖‖
    let g : ℂ → ℝ := fun z => ‖ψ z‖
    have hf : LocallyIntegrable f volume := fun z => (locallyIntegrable_log_norm_complex z).norm
    have hg : Continuous g := ψ.continuous.norm
    have hcg : HasCompactSupport g := ψ.hasCompactSupport.norm
    have hcont := hcg.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hg
    have hi := hcont.continuousOn.integrableOn_compact (μ := μ) hμ
    have hsupp : ∀ᵐ z ∂μ, z ∈ μ.support := μ.support_mem_ae
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at hi
    convert hi using 1
    funext w
    rw [convolution_mul_swap]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    change ‖ψ z * Real.log ‖z-w‖‖ = ‖Real.log ‖w-z‖‖ * ‖ψ z‖
    rw [norm_mul, norm_sub_rev, mul_comm]

/-- The potential of the actual planar ellipse law has distributional Laplacian 2π times that law. -/
theorem integral_ellipticLogPotential_planeTestLaplacian
    (c : ℂ) (hc : ‖c‖ < 1) (φ : PlaneTestFunction) :
    (∫ z : ℂ, ellipticLogPotential 1 c z * planeTestLaplacian φ z) =
      2 * Real.pi * ∫ w, φ w ∂ellipticMeasure 1 c := by
  let : IsProbabilityMeasure (ellipticMeasure 1 c) :=
    ellipticMeasure_probability 1 c zero_lt_one hc
  have hi := integrable_log_pole_test_prod (ellipticMeasure 1 c)
    (isCompact_support_ellipticMeasure 1 c) (planeTestLaplacian φ)
  calc
    _ = ∫ z : ℂ, ∫ w, planeTestLaplacian φ z * Real.log ‖z-w‖ ∂ellipticMeasure 1 c := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      change ellipticLogPotential 1 c z * planeTestLaplacian φ z =
        ∫ w, planeTestLaplacian φ z * Real.log ‖z-w‖ ∂ellipticMeasure 1 c
      rw [integral_const_mul]
      rw [ellipticLogPotential]
      ring
    _ = ∫ w, (∫ z : ℂ, planeTestLaplacian φ z * Real.log ‖z-w‖ ∂volume) ∂ellipticMeasure 1 c := by
      have hswap : Integrable (fun p : ℂ × ℂ => planeTestLaplacian φ p.1 *
          Real.log ‖p.1-p.2‖) (volume.prod (ellipticMeasure 1 c)) := hi.swap
      exact integral_integral_swap hswap
    _ = ∫ w, 2 * Real.pi * φ w ∂ellipticMeasure 1 c := by
      apply integral_congr_ae
      exact ae_of_all _ (fun w => integral_log_norm_sub_planeTestLaplacian w φ)
    _ = _ := integral_const_mul _ _

/-- The canonical test Laplacian cannot enlarge a test's topological support. -/
theorem tsupport_planeTestLaplacian_subset (φ : PlaneTestFunction) :
    tsupport (planeTestLaplacian φ) ⊆ tsupport φ := by
  have hx (ψ : PlaneTestFunction) : tsupport (testDx ψ) ⊆ tsupport ψ := by
    have he : (testDx ψ : ℂ → ℝ) = fun z => fderiv ℝ (ψ : ℂ → ℝ) z 1 := by
      funext z
      simp only [testDx, TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le ψ (by simp)]
    rw [he]
    exact tsupport_fderiv_apply_subset ℝ 1
  have hy (ψ : PlaneTestFunction) : tsupport (testDy ψ) ⊆ tsupport ψ := by
    have he : (testDy ψ : ℂ → ℝ) = fun z => fderiv ℝ (ψ : ℂ → ℝ) z Complex.I := by
      funext z
      simp only [testDy, TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le ψ (by simp)]
    rw [he]
    exact tsupport_fderiv_apply_subset ℝ Complex.I
  rw [planeTestLaplacian_eq_testDx_testDy]
  change tsupport ((testDx (testDx φ) : ℂ → ℝ) + (testDy (testDy φ) : ℂ → ℝ)) ⊆ tsupport φ
  exact (tsupport_add _ _).trans (union_subset ((hx _).trans (hx φ)) ((hy _).trans (hy φ)))

/-- On tests supported inside the ellipse, its actual potential may be replaced by the
source's explicit quadratic potential in the distributional identity. -/
theorem integral_planarEllipseQuadraticPotential_planeTestLaplacian
    (c : ℂ) (hc : ‖c‖ < 1) (φ : PlaneTestFunction)
    (hφ : tsupport φ ⊆ ellipse 1 c) :
    (∫ z : ℂ, planarEllipseQuadraticPotential c z * planeTestLaplacian φ z) =
      2 * Real.pi * ∫ w, φ w ∂ellipticMeasure 1 c := by
  rw [← integral_ellipticLogPotential_planeTestLaplacian c hc φ]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change planarEllipseQuadraticPotential c z * planeTestLaplacian φ z =
    ellipticLogPotential 1 c z * planeTestLaplacian φ z
  by_cases hz : planeTestLaplacian φ z = 0
  · simp only [hz, mul_zero]
  · rw [ellipticLogPotential_one_eq_quadratic c z hc
      (hφ ((tsupport_planeTestLaplacian_subset φ) (subset_tsupport _ hz)))]

/-- The source interior-support formulation of the same exact quadratic test identity. -/
theorem integral_planarEllipseQuadraticPotential_planeTestLaplacian_of_interior
    (c : ℂ) (hc : ‖c‖ < 1) (φ : PlaneTestFunction)
    (hφ : tsupport φ ⊆ interior (ellipse 1 c)) :
    (∫ z : ℂ, planarEllipseQuadraticPotential c z * planeTestLaplacian φ z) =
      2 * Real.pi * ∫ w, φ w ∂ellipticMeasure 1 c :=
  integral_planarEllipseQuadraticPotential_planeTestLaplacian c hc φ (hφ.trans interior_subset)

/-- Literal distribution equality for the actual continuous ellipse logarithmic potential. -/
theorem ellipticLogDistribution_laplacian_eq
    (c : ℂ) (hc : ‖c‖ < 1) :
    planeDistributionLaplacian
      (Distribution.ofFun (⊤ : Opens ℂ) (ellipticLogPotential 1 c) volume ⊤) =
      (2 * Real.pi) • Distribution.ofFun (⊤ : Opens ℂ) (1 : ℂ → ℝ) (ellipticMeasure 1 c) ⊤ := by
  let : IsProbabilityMeasure (ellipticMeasure 1 c) :=
    ellipticMeasure_probability 1 c zero_lt_one hc
  ext φ
  rw [planeDistributionLaplacian_apply,
    Distribution.ofFun_apply ((continuous_unit_ellipticLogPotential c hc).locallyIntegrable.locallyIntegrableOn _)]
  rw [smul_apply, Distribution.ofFun_apply (f := (1 : ℂ → ℝ))
    (locallyIntegrableOn_const (μ := ellipticMeasure 1 c) (1 : ℝ))]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  simpa only [mul_comm] using integral_ellipticLogPotential_planeTestLaplacian c hc φ

end HeatFlow
