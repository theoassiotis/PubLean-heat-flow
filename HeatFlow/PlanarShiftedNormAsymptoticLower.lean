module

public import HeatFlow.PolynomialDiskPotentialAverage
public import HeatFlow.DiskAverageContinuity
public import HeatFlow.EllipticLogPotentialInterior
public import HeatFlow.PlanarStirlingTails

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic lower rates for actual shifted Gaussian norms from the initial empirical law. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Real Set Metric Filter
open scoped Topology

namespace HeatFlow

/-- Exact logarithmic form of the finite shifted-norm lower bound. -/
theorem log_planarShiftedPolynomialNormSq_ge_disk_zeroMeasure
    (N : Size) (v : ℝ) (c a : ℂ) (hc : ‖c‖ < v)
    {p : Polynomial ℂ} (hp : p.Monic) (b : ℂ) (R : ℝ) (hR : 0 < R) :
    2 * (∫ w, diskLogPotential R (w - b) ∂zeroMeasure N p) -
        (Real.pi * R ^ 2)⁻¹ * (∫ z in ball b R, ellipticScalarQuadratic v c a z) +
      Real.log ((N : ℝ) * R ^ 2 / Real.sqrt (v ^ 2 - ‖c‖ ^ 2)) / (N : ℝ) ≤
      Real.log (planarShiftedPolynomialNormSq N v c a p) / (N : ℝ) := by
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.pos
  have hsqrt := Real.sqrt_pos.mpr (ellipticScalar_discriminant_pos v c hc)
  have hcoef : 0 < (N : ℝ) * R ^ 2 / Real.sqrt (v ^ 2 - ‖c‖ ^ 2) :=
    div_pos (mul_pos hn (sq_pos_of_pos hR)) hsqrt
  have hb := planarShiftedPolynomialNormSq_ge_disk_zeroMeasure N v c a hc hp b R hR
  have hh := Real.log_le_log (mul_pos hcoef (Real.exp_pos _)) hb
  rw [Real.log_mul hcoef.ne' (Real.exp_ne_zero _), Real.log_exp] at hh
  have hd := div_le_div_of_nonneg_right hh hn.le
  convert hd using 1
  field_simp
  ring

/-- The exact Gaussian-density disk prefactor is subexponential at every fixed positive radius. -/
theorem tendsto_log_shiftedNorm_disk_prefactor (v : ℝ) (c : ℂ) (hc : ‖c‖ < v)
    (R : ℝ) (hR : 0 < R) :
    Tendsto (fun N : Size => Real.log ((N : ℝ) * R ^ 2 /
      Real.sqrt (v ^ 2 - ‖c‖ ^ 2)) / (N : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Real.sqrt (v ^ 2 - ‖c‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (ellipticScalar_discriminant_pos v c hc)).ne'
  have he (N : Size) : Real.log ((N : ℝ) * R ^ 2 / Real.sqrt (v ^ 2 - ‖c‖ ^ 2)) / (N : ℝ) =
      Real.log (N : ℝ) / (N : ℝ) +
        (2 * Real.log R - Real.log (Real.sqrt (v ^ 2 - ‖c‖ ^ 2))) * (N : ℝ)⁻¹ := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
    rw [Real.log_div (mul_ne_zero hn (pow_ne_zero 2 hR.ne')) hsqrt,
      Real.log_mul hn (pow_ne_zero 2 hR.ne'), Real.log_pow]
    ring
  simp_rw [he]
  have hinv : Tendsto (fun N : Size => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_real_size_atTop
  simpa only [mul_zero, add_zero] using tendsto_log_div_size.add
    (hinv.const_mul (2 * Real.log R - Real.log (Real.sqrt (v ^ 2 - ‖c‖ ^ 2))))

/-- The exact interior shifted-norm lower rate from weak convergence of the actual zero laws.
The input is an arbitrary deterministic monic polynomial sequence of its stated degree. -/
theorem eventually_planarShiftedPolynomialNormSq_log_lower
    (p : Size → Polynomial ℂ) (hp : ∀ N, (p N).Monic)
    (hdegree : ∀ N, (p N).natDegree = (N : ℕ))
    (c : ℂ) (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1)
    (hw : Weakly atTop (fun N => zeroMeasure N (p N)) (ellipticMeasure 1 c))
    (u : ℂ) (hu : ‖u‖ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : Size in atTop,
      -1 + (1 - v) * ‖u‖ ^ 2 - ε ≤
        Real.log (planarShiftedPolynomialNormSq N v c (((1-v : ℝ) : ℂ) * u) (p N)) /
          (N : ℝ) := by
  have hc1 : ‖c‖ < 1 := hc.trans hv
  let b := planarEllipseMap c u
  let a : ℂ := ((1-v : ℝ) : ℂ) * u
  let q : ℂ → ℝ := ellipticScalarQuadratic v c a
  let rate : ℝ := -1 + (1-v) * ‖u‖ ^ 2
  have hq : Continuous q := continuous_ellipticScalarQuadratic v c a
  let : IsProbabilityMeasure (ellipticMeasure 1 c) :=
    ellipticMeasure_probability 1 c zero_lt_one hc1
  have hb : b ∈ ellipse 1 c := by
    refine ⟨u, hu.le, ?_⟩
    simp only [b, planarEllipseMap, Real.sqrt_one, Complex.ofReal_one, one_mul, div_one]
  have hrate : 2 * ellipticLogPotential 1 c b - q b = rate := by
    rw [ellipticLogPotential_one_eq_quadratic c b hc1 hb]
    have h := planarEllipseQuadraticPotential_sub_shifted v c u b hc hv
    simpa only [b, q, a, rate, sub_self, planarQuadraticDifference,
      ellipticScalarQuadratic, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, Complex.zero_re, div_zero, zero_div, sub_zero] using h
  have hlim := (tendsto_integral_diskLogPotential_ellipticMeasure_one c b hc1).const_mul 2 |>.sub
    (tendsto_diskAverage_continuous q hq b)
  rw [hrate] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds (show rate - ε/3 < rate by linarith))).exists
  let R := smallDiskRadius k
  have hR : 0 < R := smallDiskRadius_pos k
  have hg : Continuous (fun w : ℂ => diskLogPotential R (w-b)) :=
    (continuous_diskLogPotential R hR).comp (continuous_id.sub continuous_const)
  have hgi : Integrable (fun w : ℂ => diskLogPotential R (w-b)) (ellipticMeasure 1 c) := by
    have hh := hg.continuousOn.integrableOn_compact (μ := ellipticMeasure 1 c)
      (isCompact_support_ellipticMeasure 1 c)
    have hsupp : ∀ᵐ z ∂ellipticMeasure 1 c, z ∈ (ellipticMeasure 1 c).support :=
      (ellipticMeasure 1 c).support_mem_ae
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at hh
  have hevent := hw.eventually_integral_continuous_bddBelow_ge
    (fun N => isProbabilityMeasure_zeroMeasure N (p N) (hdegree N))
    (fun w => diskLogPotential R (w-b)) hg (Real.log R - 1/2)
    (fun w => diskLogPotential_ge R hR (w-b))
    (fun N => integrable_real_zeroMeasure N (p N) _) hgi (ε/6) (by linarith)
  have hpref := (tendsto_log_shiftedNorm_disk_prefactor v c hc R hR).eventually
    (lt_mem_nhds (show -(ε/3) < (0 : ℝ) by linarith))
  filter_upwards [hevent, hpref] with N hN hP
  have hfinite := log_planarShiftedPolynomialNormSq_ge_disk_zeroMeasure N v c a hc
    (hp N) b R hR
  change rate - ε ≤ _
  change rate - ε/3 < 2 * (∫ w, diskLogPotential R (w-b) ∂ellipticMeasure 1 c) -
    (Real.pi * R^2)⁻¹ * (∫ z in ball b R, q z) at hk
  change 2 * (∫ w, diskLogPotential R (w-b) ∂zeroMeasure N (p N)) -
    (Real.pi * R^2)⁻¹ * (∫ z in ball b R, q z) + _ ≤ _ at hfinite
  linarith

end HeatFlow
