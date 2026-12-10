module

public import HeatFlow.EllipticMeanDensityLocalization
public import HeatFlow.EllipticMeanSpectrumMeasure
public import HeatFlow.PlanarStirlingTails
public import HeatFlow.SchurUpperVolume
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace HeatFlow

private theorem integral_abs_sub_eq_twice_outside {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s) {p q : X → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ) (heq : (∫ z, p z ∂μ) = ∫ z, q z ∂μ)
    (hp0 : ∀ z, 0 ≤ p z) (hle : ∀ z ∈ s, p z ≤ q z) (hq0 : ∀ z ∉ s, q z = 0) :
    (∫ z, |p z - q z| ∂μ) = 2 * ∫ z in sᶜ, p z ∂μ := by
  have h (z) : |p z - q z| = (q z - p z) + 2 * sᶜ.indicator p z := by
    by_cases hz : z ∈ s
    · have hz' : z ∉ sᶜ := by simpa using hz
      rw [Set.indicator_of_notMem hz', abs_of_nonpos (sub_nonpos.mpr (hle z hz))]
      ring
    · have hz' : z ∈ sᶜ := hz
      rw [Set.indicator_of_mem hz', hq0 z hz, sub_zero, abs_of_nonneg (hp0 z)]
      ring
  simp_rw [h]
  have hi : Integrable (fun z => q z - p z) μ := hq.sub hp
  have hi' : Integrable (fun z => 2 * sᶜ.indicator p z) μ := (hp.indicator hs.compl).const_mul 2
  rw [integral_add hi hi', integral_sub hq hp,
    heq, sub_self, zero_add, integral_const_mul, integral_indicator hs.compl]

private theorem integrable_mul_boundedContinuous {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {p : X → ℝ}
    (hp : Integrable p μ) (f : BoundedContinuousFunction X ℝ) :
    Integrable (fun z => p z * f z) μ := by
  apply (hp.norm.mul_const ‖f‖).mono'
    (hp.aestronglyMeasurable.mul f.continuous.measurable.aestronglyMeasurable)
  filter_upwards with z
  change ‖p z * f z‖ ≤ ‖p z‖ * ‖f‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm z) (norm_nonneg _)

private theorem abs_integral_mul_sub_le_twice_outside {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) {p q : X → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ) (heq : (∫ z, p z ∂μ) = ∫ z, q z ∂μ)
    (hp0 : ∀ z, 0 ≤ p z) (hle : ∀ z ∈ s, p z ≤ q z) (hq0 : ∀ z ∉ s, q z = 0)
    (f : BoundedContinuousFunction X ℝ) :
    |(∫ z, p z * f z ∂μ) - ∫ z, q z * f z ∂μ| ≤
      2 * ‖f‖ * ∫ z in sᶜ, p z ∂μ := by
  have hpF := integrable_mul_boundedContinuous hp f
  have hqF := integrable_mul_boundedContinuous hq f
  rw [← integral_sub hpF hqF]
  calc
    _ ≤ ∫ z, |p z * f z - q z * f z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, |p z - q z| * ‖f‖ ∂μ := by
      apply integral_mono (hpF.sub hqF).abs ((hp.sub hq).abs.mul_const ‖f‖)
      intro z
      change |p z * f z - q z * f z| ≤ |p z - q z| * ‖f‖
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm z)
        (abs_nonneg _)
    _ = _ := by
      rw [integral_mul_const, integral_abs_sub_eq_twice_outside hs hp hq heq hp0 hle hq0]
      ring

private theorem exists_ellipticMeanSpectrumDensity_majorant (c : ℂ) (hc : ‖c‖ < 1) :
    ∃ B : ℂ → ℝ, Integrable B ∧ ∀ N z, ellipticMeanSpectrumDensity N c z ≤ B z := by
  let C := (Real.pi * (1 - ‖c‖ ^ 2))⁻¹
  let A := (Real.pi * Real.sqrt (1 - ‖c‖ ^ 2) *
    Real.sqrt (1 - ‖c‖ ^ 2 * (1/8 : ℝ) ^ 2))⁻¹
  let s := closedBall (0 : ℂ) 6
  let B : ℂ → ℝ := s.indicator (fun _ => C) +
    (fun z => (A * Real.exp (Real.log 8)) * Real.exp (-(1/4 : ℝ) * ‖z‖ ^ 2))
  have hA : 0 ≤ A := by unfold A; positivity
  have hC : 0 ≤ C := by
    have hd : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
    exact inv_nonneg.mpr (mul_nonneg Real.pi_pos.le hd)
  have hcomp : IsCompact s := isCompact_closedBall _ _
  have hI : Integrable B := by
    apply Integrable.add
    · exact (integrableOn_const (C := C) hcomp.measure_lt_top.ne).integrable_indicator
        hcomp.isClosed.measurableSet
    · exact (integrable_exp_neg_mul_complex_norm_sq (1/4) (by positivity)).const_mul _
  refine ⟨B, hI, ?_⟩
  intro N z
  by_cases hz : z ∈ s
  · change _ ≤ s.indicator (fun _ => C) z + _
    rw [Set.indicator_of_mem hz]
    exact (ellipticMeanSpectrumDensity_le_ellipseDensity N c z hc).trans
      (le_add_of_nonneg_right (by positivity))
  · have hz' : 6 < ‖z‖ := by simpa [s, mem_closedBall, dist_zero_right] using hz
    have hlog : Real.log 8 ≤ 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hrate : Real.log 8 - ‖z‖ ^ 2 / 4 ≤ 0 := by nlinarith
    let t : ℝ≥0 := 1/8
    have ht1 : t ≤ 1 := (div_le_one (by norm_num : (0 : ℝ≥0) < 8)).mpr (by norm_num)
    have hbound := ellipticMeanSpectrumDensity_le_tilt N c z hc t (by norm_num [t]) ht1
    change ellipticMeanSpectrumDensity N c z ≤ A * Real.exp ((N : ℝ) *
      (ellipticMehlerExponent c z (1/8) - ellipticScalarQuadratic 1 c 0 z - Real.log (1/8))) at hbound
    have hN : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show 1 ≤ (N : ℕ) from N.pos)
    have hE := ellipticMehlerRate_one_eighth_le c z hc
    have harg : (N : ℝ) *
        (ellipticMehlerExponent c z (1/8) - ellipticScalarQuadratic 1 c 0 z - Real.log (1/8)) ≤
          Real.log 8 - ‖z‖ ^ 2 / 4 := by
      calc
        _ ≤ (N : ℝ) * (Real.log 8 - ‖z‖ ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hN) (neg_nonneg.mpr hrate)]
    apply hbound.trans
    change _ ≤ s.indicator (fun _ => C) z +
      (A * Real.exp (Real.log 8)) * Real.exp (-(1/4 : ℝ) * ‖z‖ ^ 2)
    rw [Set.indicator_of_notMem hz, zero_add, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA

private theorem tendsto_ellipticMeanSpectrumDensity_outside (c z : ℂ) (hc : ‖c‖ < 1)
    (hz : z ∉ ellipse 1 c) :
    Tendsto (fun N : Size => ellipticMeanSpectrumDensity N c z) atTop (𝓝 0) := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_ellipticMehlerExponent_lt_outside c z hc hz
  let t : ℝ≥0 := ⟨r, hr0.le⟩
  let A := (Real.pi * Real.sqrt (1 - ‖c‖ ^ 2) *
    Real.sqrt (1 - ‖c‖ ^ 2 * r ^ 2))⁻¹
  let E := ellipticMehlerExponent c z r - ellipticScalarQuadratic 1 c 0 z - Real.log r
  have ht : t ≤ 1 := by exact_mod_cast hr1.le
  have harg : Tendsto (fun N : Size => (N : ℝ) * E) atTop atBot :=
    tendsto_real_size_atTop.atTop_mul_const_of_neg hr
  have hlim : Tendsto (fun N : Size => A * Real.exp ((N : ℝ) * E)) atTop (𝓝 0) := by
    have h : Tendsto (fun N : Size => Real.exp ((N : ℝ) * E)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    simpa only [mul_zero] using h.const_mul A
  exact squeeze_zero (fun N => ellipticMeanSpectrumDensity_nonneg N c z)
    (fun N => ellipticMeanSpectrumDensity_le_tilt N c z hc t hr0 ht) hlim

/-- The expected eigenvalue density has vanishing integral outside the closed ellipse. -/
theorem tendsto_integral_ellipticMeanSpectrumDensity_outside (c : ℂ) (hc : ‖c‖ < 1) :
    Tendsto (fun N : Size => ∫ z in (ellipse 1 c)ᶜ, ellipticMeanSpectrumDensity N c z)
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hdom⟩ := exists_ellipticMeanSpectrumDensity_majorant c hc
  let s := (ellipse 1 c)ᶜ
  have hs : MeasurableSet s := (isCompact_ellipse 1 c).isClosed.measurableSet.compl
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict s) (l := (atTop : Filter Size))
    (F := fun N => ellipticMeanSpectrumDensity N c) (f := fun _ => (0 : ℝ)) B
    (Eventually.of_forall fun N => (continuous_ellipticMeanSpectrumDensity N c).aestronglyMeasurable)
    (Eventually.of_forall fun N => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ellipticMeanSpectrumDensity_nonneg N c z)]
      exact hdom N z)
    hB.integrableOn
    ((ae_restrict_mem hs).mono fun z hz => tendsto_ellipticMeanSpectrumDensity_outside c z hc hz)
  simpa only [integral_zero, s] using h

private theorem integral_density_eq_one {p : ℂ → ℝ}
    (hp : Integrable p) (hp0 : ∀ z, 0 ≤ p z) (hm : IsProbabilityMeasure
      ((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (p z)))) :
    (∫ z, p z) = 1 := by
  have h : ((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (p z))) univ = 1 :=
    @measure_univ _ _ _ hm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  apply ENNReal.ofReal_eq_one.mp
  rw [ofReal_integral_eq_lintegral_ofReal hp (Eventually.of_forall hp0)]
  exact h

private theorem integral_withDensity_ofReal_mul {p : ℂ → ℝ} (hp : Measurable p)
    (hp0 : ∀ z, 0 ≤ p z) (f : ℂ → ℝ) :
    (∫ z, f z ∂((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (p z)))) =
      ∫ z, p z * f z := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp0 _), smul_eq_mul]

/-- Mean spectral convergence in Lemma 3.3, derived from the exact finite
mean density and Mehler's finite-kernel localization. -/
theorem weakly_ellipticMeanSpectrumMeasure (c : ℂ) (hc : ‖c‖ < 1) :
    Weakly atTop (fun N : Size => ellipticMeanSpectrumMeasure N c) (ellipticMeasure 1 c) := by
  let s := ellipse 1 c
  let C := (Real.pi * (1 - ‖c‖ ^ 2))⁻¹
  let q : ℂ → ℝ := s.indicator (fun _ => C)
  have hs : MeasurableSet s := (isCompact_ellipse 1 c).isClosed.measurableSet
  have hq : Measurable q := measurable_const.indicator hs
  have hqI : Integrable q :=
    (integrableOn_const (C := C) (isCompact_ellipse 1 c).measure_lt_top.ne).integrable_indicator hs
  have hC : 0 ≤ C := by
    have hD : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
    exact inv_nonneg.mpr (mul_nonneg Real.pi_pos.le hD)
  have hq0 (z) : 0 ≤ q z := Set.indicator_nonneg (fun _ _ => hC) _
  have hqD : ellipticMeasure 1 c = volume.withDensity (fun z => ENNReal.ofReal (q z)) := by
    have h : (fun z => ENNReal.ofReal (q z)) = s.indicator (fun _ => ENNReal.ofReal C) := by
      funext z
      by_cases hz : z ∈ s <;> simp [q, hz]
    rw [h, withDensity_indicator hs, withDensity_const]
    simp only [ellipticMeasure, one_pow, one_div, s, C]
  have hqM : (∫ z, q z) = 1 := integral_density_eq_one hqI hq0
    (hqD ▸ ellipticMeasure_probability 1 c zero_lt_one hc)
  obtain ⟨B, hB, hdom⟩ := exists_ellipticMeanSpectrumDensity_majorant c hc
  have hp0 (N : Size) (z : ℂ) := ellipticMeanSpectrumDensity_nonneg N c z
  have hpI (N : Size) : Integrable (ellipticMeanSpectrumDensity N c) := by
    apply hB.mono' (continuous_ellipticMeanSpectrumDensity N c).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hp0 N z)]
    exact hdom N z
  have hpM (N : Size) : (∫ z, ellipticMeanSpectrumDensity N c z) = 1 :=
    integral_density_eq_one (hpI N) (hp0 N)
      (ellipticMeanSpectrumMeasure_eq_withDensity N c hc ▸
        isProbabilityMeasure_ellipticMeanSpectrumMeasure N c hc)
  intro f
  have hd (N : Size) : |(∫ z, f z ∂ellipticMeanSpectrumMeasure N c) -
      ∫ z, f z ∂ellipticMeasure 1 c| ≤
        2 * ‖f‖ * ∫ z in sᶜ, ellipticMeanSpectrumDensity N c z := by
    rw [ellipticMeanSpectrumMeasure_eq_withDensity N c hc, hqD,
      integral_withDensity_ofReal_mul (continuous_ellipticMeanSpectrumDensity N c).measurable (hp0 N),
      integral_withDensity_ofReal_mul hq hq0]
    apply abs_integral_mul_sub_le_twice_outside hs (hpI N) hqI ((hpM N).trans hqM.symm) (hp0 N)
      _ _ f
    · intro z hz
      rw [show q z = C from Set.indicator_of_mem hz _]
      exact ellipticMeanSpectrumDensity_le_ellipseDensity N c z hc
    · intro z hz
      exact Set.indicator_of_notMem hz _
  have h0 := (tendsto_integral_ellipticMeanSpectrumDensity_outside c hc).const_mul (2 * ‖f‖)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) hd (by simpa only [mul_zero, s] using h0)

end HeatFlow
