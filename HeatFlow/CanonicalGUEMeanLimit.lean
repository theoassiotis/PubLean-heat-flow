module

public import HeatFlow.CanonicalGUEMomentScale
public import HeatFlow.CompactMomentWeakLimit
public import HeatFlow.EllipseSemicircleMoments
public import HeatFlow.EllipticMeanPolynomialTests
public import HeatFlow.EllipticMeanTraceMoments
public import HeatFlow.GaussianHolomorphicMoments

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace HeatFlow

/-- If the finite holomorphic trace transport holds, the actual normalized GUE
mean laws converge to the variance-one semicircle. The comparison uses each
strict ellipse first, then takes its collapsing parameter to one. -/
theorem canonicalGUEMeanSemicircleLimit_of_finite_moment_transport
    (htransport : ∀ (N : Size) (c : ℝ), 0 < c → c < 1 → ∀ k : ℕ,
      (∫ x : ℝ, x ^ k ∂(meanDeformedGUELaw N c (Conditional.zeroHermitianSource N) : Measure ℝ)) =
        ∫ z : ℂ, (z ^ k).re ∂ellipticMeanSpectrumMeasure N (c : ℂ)) :
    Conditional.CanonicalGUEMeanSemicircleLimit := by
  unfold Conditional.CanonicalGUEMeanSemicircleLimit
  have hc : IsCompact (semicircleMeasure 1).support := by
    rw [support_semicircleMeasure 1 zero_lt_one]
    exact isCompact_Icc
  apply weakly_of_pow_moments_of_compact_support atTop hc
    (fun N k => integrable_pow_meanCanonicalGUELaw N 1 zero_le_one k)
  intro k
  let f (c : ℝ) := (Real.sqrt c ^ k)⁻¹ * ∫ z : ℂ, (z ^ k).re ∂ellipticMeasure 1 (c : ℂ)
  let a (N : Size) :=
    ∫ x : ℝ, x ^ k ∂(meanDeformedGUELaw N 1 (Conditional.zeroHermitianSource N) : Measure ℝ)
  have hlimit (c : ℝ) (h0 : 0 < c) (h1 : c < 1) :
      Tendsto a atTop (𝓝 (f c)) := by
    have hc : ‖(c : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos h0] using h1
    have h := (tendsto_integral_re_pow_ellipticMeanSpectrumMeasure (c : ℂ) hc k).const_mul
      (Real.sqrt c ^ k)⁻¹
    have he (N : Size) : (Real.sqrt c ^ k)⁻¹ *
        (∫ z : ℂ, (z ^ k).re ∂ellipticMeanSpectrumMeasure N (c : ℂ)) = a N := by
      rw [← htransport N c h0 h1 k, integral_pow_meanCanonicalGUELaw_scale N h0.le k]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Real.sqrt_pos.mpr h0).ne'), one_mul]
    change Tendsto (fun N => (Real.sqrt c ^ k)⁻¹ *
      (∫ z : ℂ, (z ^ k).re ∂ellipticMeanSpectrumMeasure N (c : ℂ))) atTop (𝓝 (f c)) at h
    simpa only [he] using h
  have hbase := hlimit (1/2) (by norm_num) (by norm_num)
  have he : f =ᶠ[𝓝[Ioo (0 : ℝ) 1] 1] fun _ => f (1/2) := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact tendsto_nhds_unique (hlimit c hc.1 hc.2) hbase
  have hnb : NeBot (𝓝[Ioo (0 : ℝ) 1] 1) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨zero_le_one, le_rfl⟩
  have hcollapse : Tendsto f (𝓝[Ioo (0 : ℝ) 1] 1)
      (𝓝 (∫ x : ℝ, x ^ k ∂semicircleMeasure 1)) :=
    tendsto_scaled_ellipticMeasure_re_pow_semicircle k
  have hidentity := tendsto_nhds_unique hcollapse
    ((tendsto_const_nhds (x := f (1/2))).congr' he.symm)
  change Tendsto a atTop (𝓝 (∫ x : ℝ, x ^ k ∂semicircleMeasure 1))
  rwa [hidentity]

/-- At each finite size, identical pseudocovariance identifies the actual GUE
mean moments with holomorphic moments of the strict elliptic ensemble. -/
theorem integral_pow_meanCanonicalGUELaw_eq_ellipticMeanSpectrumMeasure
    (N : Size) (c : ℝ) (h0 : 0 < c) (h1 : c < 1) (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂(meanDeformedGUELaw N c (Conditional.zeroHermitianSource N) : Measure ℝ)) =
      ∫ z : ℂ, (z ^ k).re ∂ellipticMeanSpectrumMeasure N (c : ℂ) := by
  have hc : ‖(c : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos h0] using h1
  have hA := ellipticCoordinateReassembly_elliptic N 1 (c : ℂ) hc.le
  have hB := finiteGUE_elliptic N c h0.le
  rw [integral_pow_meanCanonicalGUELaw_eq_normalizedPowerTrace N c h0.le k,
    hA.integral_re_pow_ellipticMeanSpectrumMeasure_eq_trace hc k
      (integrable_re_pow_ellipticMeanSpectrumMeasure N _ hc k)]
  have h := hB.integral_polynomial_eq_of_pseudocovariance hA
    (Matrix.trace (matrixPolynomialVariables N ^ k))
  simp_rw [eval_trace_matrixPolynomialVariables_pow] at h
  simp only [normalizedPowerTrace, integral_div, h]

/-- Actual canonical GUE mean laws converge weakly to the variance-one
semicircle, with the fixed-size covariance transport and all limit steps discharged. -/
theorem canonicalGUEMeanSemicircleLimit : Conditional.CanonicalGUEMeanSemicircleLimit :=
  canonicalGUEMeanSemicircleLimit_of_finite_moment_transport
    integral_pow_meanCanonicalGUELaw_eq_ellipticMeanSpectrumMeasure

end HeatFlow
