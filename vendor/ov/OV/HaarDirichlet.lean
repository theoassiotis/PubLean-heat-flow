module

public import OV.ComplexRadial

/-! # The Haar-row Dirichlet law, with shape=1 and rate=1

This closes the probability identity required by theta=1 orbital branching.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OV.MatrixModel

theorem gamma_one_apply {s : Set ℝ} (hs : MeasurableSet s) :
    gammaMeasure 1 1 s = ∫⁻ t in Ioi (0 : ℝ), s.indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t := by
  have hpdf : gammaPDF 1 1 = (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) := by
    funext t
    by_cases ht : 0 ≤ t <;> simp [gammaPDF_eq, ht, Real.Gamma_one, Set.indicator, Set.mem_Ici]
  rw [gammaMeasure, withDensity_apply _ hs, ← lintegral_indicator hs, hpdf]
  have he : s.indicator ((Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t)))) =
      (Ici (0 : ℝ)).indicator (s.indicator (fun t => ENNReal.ofReal (Real.exp (-t)))) := by
    funext t
    by_cases ht : t ∈ s <;> by_cases ht0 : t ∈ Ici (0 : ℝ) <;> simp [Set.indicator, ht, ht0]
  rw [he, lintegral_indicator measurableSet_Ici]
  exact setLIntegral_congr Ioi_ae_eq_Ici.symm

/-- A complex Gaussian with real/imaginary variances one has |Z|^2/2
distributed as Gamma(shape=1, rate=1). -/
theorem stdGaussian_complex_halfSquared_gamma :
    (stdGaussian ℂ).map (fun z : ℂ => ‖z‖ ^ 2 / 2) = gammaMeasure 1 1 := by
  ext s hs
  have hm : Measurable (fun z : ℂ => ‖z‖ ^ 2 / 2) := by fun_prop
  let g : ℝ → ℝ≥0∞ := s.indicator (fun t => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-t)))
  have hg : Measurable g := by dsimp [g]; fun_prop
  rw [Measure.map_apply hm hs, stdGaussian_complex_density, withDensity_apply _ (hm hs),
    ← lintegral_indicator (hm hs), gamma_one_apply hs]
  calc
    _ = ∫⁻ z : ℂ, g (‖z‖ ^ 2 / 2) := by
      apply lintegral_congr
      intro z
      by_cases hz : ‖z‖ ^ 2 / 2 ∈ s <;>
        simp [g, complexGaussianPDF, Set.indicator, Set.preimage, hz, neg_div]
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Ioi (0 : ℝ), g t :=
      complex_halfSquare_lintegral hg
    _ = _ := by
      rw [← lintegral_const_mul _ hg]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t _
      change ENNReal.ofReal (2 * Real.pi) * g t = s.indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t
      by_cases ht : t ∈ s
      · simp only [g, Set.indicator_of_mem ht]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
        congr 1
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
      · simp [g, Set.indicator_of_notMem ht]

theorem gaussianSquaredGamma : GaussianSquaredGamma :=
  gaussianSquaredGamma_of_scalar stdGaussian_complex_halfSquared_gamma

/-- The complete Haar-row squared-modulus identity, in the precise Gamma
normalisation used by the existing Dixon–Anderson kernel. -/
theorem haarRowDirichlet : HaarRowDirichlet :=
  haarRowDirichlet_of_gaussianSquaredGamma gaussianSquaredGamma

/-- Haar orbital compression has exactly the theta=1 Dixon–Anderson link. -/
theorem matrixOrbitalKernel_compression_spectrum (N : ℕ) (x : Tuple (N + 1)) :
    (matrixOrbitalKernel (N + 1) x).map
      (fun A => eigenvalues (restrict (Nat.le_succ N) A)) =
        Orbital.dixonAndersonKernel N 1 (by norm_num) x :=
  compression_spectrum_law_of_haarRowDirichlet haarRowDirichlet N x

end OV.MatrixModel
