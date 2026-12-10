module

public import HeatFlow.RTransformExistence
public import HeatFlow.PasturFixedPoint
public import HeatFlow.PasturDensity
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
The deterministic Pastur identification used in arXiv:2608.05185v2, Lemma 5.1.
The actual upper-half-plane equation forces compact output support and the exact
R-transform addition germ. The support enclosure is deliberately generous;
no sharp support endpoint is claimed. The zero-variance endpoint is included.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace HeatFlow

/-- Reciprocal coordinate of the Pastur subordination argument. -/
def pasturReciprocalShift (μ : Measure ℝ) (s : ℝ) (t : ℂ) : ℂ :=
  t / (1 - (s : ℂ) * t * reciprocalCauchyTransform μ t)

/-- The Pastur equation in coordinates regular at infinity, on the lower half-plane. -/
theorem reciprocalCauchyTransform_pastur_eq_of_im_neg
    (μ₀ μ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (s : ℝ) (hs : 0 ≤ s)
    (hP : ∀ z : ℂ, 0 < z.im → cauchyTransform μ z =
      cauchyTransform μ₀ (z - (s : ℂ) * cauchyTransform μ z))
    (t : ℂ) (ht : t.im < 0) :
    reciprocalCauchyTransform μ t =
      reciprocalCauchyTransform μ₀ (pasturReciprocalShift μ s t) := by
  have ht0 : t ≠ 0 := by intro hh; simp [hh] at ht
  have hz : 0 < (t⁻¹).im := by
    rw [Complex.inv_im]
    exact div_pos (neg_pos.mpr ht) (Complex.normSq_pos.mpr ht0)
  have he : reciprocalCauchyTransform μ t = cauchyTransform μ t⁻¹ :=
    (cauchyTransform_inv_eq_mul_compactGenerating μ ht0).symm
  let z := t⁻¹ - (s : ℂ) * reciprocalCauchyTransform μ t
  have hzi : 0 < z.im := by
    rw [show z = t⁻¹ - (s : ℂ) * cauchyTransform μ t⁻¹ by rw [← he]]
    exact pastur_shift_im_pos s hs hz (im_cauchyTransform_neg μ t⁻¹ hz).le
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hzi
  have hshift : pasturReciprocalShift μ s t = z⁻¹ := by
    have hzalg : z = (1 - (s : ℂ) * t * reciprocalCauchyTransform μ t) * t⁻¹ := by
      dsimp [z]
      field_simp
    rw [pasturReciprocalShift, hzalg, mul_inv_rev, inv_inv, div_eq_mul_inv]
  rw [hshift]
  have hzero : reciprocalCauchyTransform μ₀ z⁻¹ = cauchyTransform μ₀ z := by
    simpa only [inv_inv, reciprocalCauchyTransform] using
      (cauchyTransform_inv_eq_mul_compactGenerating μ₀ (inv_ne_zero hz0)).symm
  rw [hzero]
  exact he.trans (by simpa only [z, he] using hP t⁻¹ hz)

private theorem analyticAt_reciprocalCauchyTransform (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hc : IsCompact μ.support) :
    AnalyticAt ℂ (reciprocalCauchyTransform μ) 0 := by
  unfold reciprocalCauchyTransform
  exact analyticAt_id.mul (hasFPowerSeriesAt_compactCauchyMomentGenerating μ hc).analyticAt

private theorem analyticAt_pasturReciprocalShift (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hc : IsCompact μ.support) (s : ℝ) :
    AnalyticAt ℂ (pasturReciprocalShift μ s) 0 := by
  have hT := analyticAt_reciprocalCauchyTransform μ hc
  unfold pasturReciprocalShift
  apply analyticAt_id.div
    (analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).mul hT))
  simp

/-- Analytic continuation turns the actual half-plane equation into an exact reciprocal germ. -/
theorem eventually_reciprocalCauchyTransform_pastur_eq
    (μ₀ μ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (hc₀ : IsCompact μ₀.support) (hc : IsCompact μ.support) (s : ℝ) (hs : 0 ≤ s)
    (hP : ∀ z : ℂ, 0 < z.im → cauchyTransform μ z =
      cauchyTransform μ₀ (z - (s : ℂ) * cauchyTransform μ z)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), reciprocalCauchyTransform μ t =
      reciprocalCauchyTransform μ₀ (pasturReciprocalShift μ s t) := by
  have ha := analyticAt_reciprocalCauchyTransform μ hc
  have hb : AnalyticAt ℂ (fun t => reciprocalCauchyTransform μ₀ (pasturReciprocalShift μ s t)) 0 := by
    have hzero : pasturReciprocalShift μ s 0 = 0 := by simp [pasturReciprocalShift]
    exact (analyticAt_reciprocalCauchyTransform μ₀ hc₀).fun_comp_of_eq
      (analyticAt_pasturReciprocalShift μ hc s) hzero
  apply (ha.frequently_eq_iff_eventually_eq hb).mp
  change ∃ᶠ t in 𝓝[≠] (0 : ℂ), t ∈
    {t | reciprocalCauchyTransform μ t = reciprocalCauchyTransform μ₀ (pasturReciprocalShift μ s t)}
  apply mem_closure_ne_iff_frequently_within.mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℂ := -(Complex.I * (ε / 2 : ℝ))
  have ht : t.im < 0 := by simp [t]; linarith
  refine ⟨t, ?_, ?_⟩
  · exact ⟨reciprocalCauchyTransform_pastur_eq_of_im_neg μ₀ μ s hs hP t ht,
      by intro hh; have hz : t = 0 := hh; simp [hz] at ht⟩
  · simp only [dist_zero_left, norm_neg, t, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith

private theorem tendsto_rTransformReciprocalCoordinate {R : ℂ → ℂ}
    (hR : AnalyticAt ℂ R 0) :
    Tendsto (rTransformReciprocalCoordinate R) (𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (fun w : ℂ => w / (1 + w * R w)) 0 :=
    continuousAt_id.div (continuousAt_const.add (continuousAt_id.mul hR.continuousAt)) (by simp)
  change Tendsto (fun w : ℂ => w / (1 + w * R w)) (𝓝 0) (𝓝 0)
  simpa only [zero_div] using hc.tendsto

private theorem eventually_rTransformReciprocalCoordinate_denominator {R : ℂ → ℂ}
    (hR : AnalyticAt ℂ R 0) : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + w * R w ≠ 0 := by
  have hc : ContinuousAt (fun w : ℂ => 1 + w * R w) 0 :=
    continuousAt_const.add (continuousAt_id.mul hR.continuousAt)
  have hn : {z : ℂ | z ≠ 0} ∈ 𝓝 (1 + (0 : ℂ) * R 0) := isOpen_ne.mem_nhds (by simp)
  exact hc.tendsto.eventually hn

private theorem inv_rTransformReciprocalCoordinate (R : ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    (rTransformReciprocalCoordinate R w)⁻¹ = w⁻¹ + R w := by
  unfold rTransformReciprocalCoordinate
  rw [inv_div, add_div, one_div, mul_div_cancel_left₀ _ hw]

private theorem inv_pasturReciprocalShift (μ : Measure ℝ) (s : ℝ) {t : ℂ} (ht : t ≠ 0) :
    (pasturReciprocalShift μ s t)⁻¹ = t⁻¹ - (s : ℂ) * reciprocalCauchyTransform μ t := by
  unfold pasturReciprocalShift
  rw [inv_div, sub_div, one_div]
  congr 1
  field_simp

/-- Any inverse germs of compact probabilities satisfying Pastur's equation
obey the exact semicircle-addition germ identity. -/
theorem HasRTransform.eventuallyEq_add_linear_of_pastur
    {μ₀ μ : Measure ℝ} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (hc₀ : IsCompact μ₀.support) (hc : IsCompact μ.support)
    {R₀ R : ℂ → ℂ} (hR₀ : HasRTransform μ₀ R₀) (hR : HasRTransform μ R)
    (s : ℝ) (hs : 0 ≤ s)
    (hP : ∀ z : ℂ, 0 < z.im → cauchyTransform μ z =
      cauchyTransform μ₀ (z - (s : ℂ) * cauchyTransform μ z)) :
    ∀ᶠ w in 𝓝 (0 : ℂ), R w = R₀ w + (s : ℂ) * w := by
  let T₀ := reciprocalCauchyTransform μ₀
  let A₀ := rTransformReciprocalCoordinate R₀
  let A := rTransformReciprocalCoordinate R
  let F := pasturReciprocalShift μ s
  have hT₀ := hasStrictDerivAt_reciprocalCauchyTransform μ₀ hc₀
  let I := hT₀.localInverse T₀ 1 0 (by simp : (1 : ℂ) ≠ 0)
  have hinv : ∀ᶠ t in 𝓝 (0 : ℂ), I (T₀ t) = t := hT₀.eventually_left_inverse (by simp)
  have hA₀ := tendsto_rTransformReciprocalCoordinate hR₀.1
  have hA := tendsto_rTransformReciprocalCoordinate hR.1
  have hF : Tendsto F (𝓝 0) (𝓝 0) := by
    simpa only [F, pasturReciprocalShift, zero_div] using
      (analyticAt_pasturReciprocalShift μ hc s).continuousAt.tendsto
  have hFA : Tendsto (fun w => F (A w)) (𝓝 0) (𝓝 0) := hF.comp hA
  have heq : ∀ᶠ w in 𝓝 (0 : ℂ), F (A w) = A₀ w := by
    filter_upwards [hFA.eventually hinv, hA₀.eventually hinv,
      hR.eventually_reciprocalCauchyTransform_comp,
      hR₀.eventually_reciprocalCauchyTransform_comp,
      hA.eventually (eventually_reciprocalCauchyTransform_pastur_eq μ₀ μ hc₀ hc s hs hP)]
      with w hi hi₀ hr hr₀ hp
    have ht : T₀ (F (A w)) = T₀ (A₀ w) := hp.symm.trans (hr.trans hr₀.symm)
    exact hi.symm.trans ((congrArg I ht).trans hi₀)
  have hlin : ContinuousAt (fun w : ℂ => R₀ w + (s : ℂ) * w) 0 :=
    hR₀.1.continuousAt.add (continuousAt_const.mul continuousAt_id)
  apply (hR.1.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hlin).mp
  have hne : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ≠ 0 := self_mem_nhdsWithin
  filter_upwards [heq.filter_mono nhdsWithin_le_nhds, hne,
    (eventually_rTransformReciprocalCoordinate_denominator hR.1).filter_mono nhdsWithin_le_nhds,
    hR.eventually_reciprocalCauchyTransform_comp.filter_mono nhdsWithin_le_nhds]
    with w hw hw0 hden hr
  have ha : A w ≠ 0 := div_ne_zero hw0 hden
  have hi := congrArg (fun z : ℂ => z⁻¹) hw
  change (pasturReciprocalShift μ s (A w))⁻¹ = (rTransformReciprocalCoordinate R₀ w)⁻¹ at hi
  rw [inv_pasturReciprocalShift μ s ha, hr, inv_rTransformReciprocalCoordinate R₀ hw0] at hi
  change (rTransformReciprocalCoordinate R w)⁻¹ - (s : ℂ) * w = w⁻¹ + R₀ w at hi
  rw [inv_rTransformReciprocalCoordinate R hw0] at hi
  linear_combination hi

/-- The upper-half-plane Pastur equation implies the exact semicircle-addition
relation when both probabilities have compact support. -/
theorem semicircleAddition_of_pastur_fixedPoint_of_compact_support
    (μ₀ μ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (hc₀ : IsCompact μ₀.support) (hc : IsCompact μ.support) (s : ℝ) (hs : 0 ≤ s)
    (hP : ∀ z : ℂ, 0 < z.im → cauchyTransform μ z =
      cauchyTransform μ₀ (z - (s : ℂ) * cauchyTransform μ z)) :
    SemicircleAddition μ₀ s μ := by
  obtain ⟨R₀, hR₀⟩ := exists_hasRTransform_of_compact_support μ₀ hc₀
  obtain ⟨R, hR⟩ := exists_hasRTransform_of_compact_support μ hc
  exact ⟨hc₀, hc, R₀, R, hR₀, hR, HasRTransform.eventuallyEq_add_linear_of_pastur hc₀ hc hR₀ hR s hs hP⟩

/-- The subordination shift has modulus at most `sqrt s`, including `s=0`. -/
theorem mul_norm_le_sqrt_of_pastur_fixedPoint (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (s : ℝ) (hs : 0 ≤ s) (z m : ℂ) (hz : 0 < z.im) (hm : m.im ≤ 0)
    (hfix : m = cauchyTransform μ₀ (z - (s : ℂ) * m)) : s * ‖m‖ ≤ Real.sqrt s := by
  rcases eq_or_lt_of_le hs with hzero | hpos
  · rw [← hzero]; simp
  · have hr := Real.sqrt_pos.mpr hpos
    have hn := norm_lt_one_div_sqrt_of_pastur_fixedPoint μ₀ s hpos z m hz hm hfix
    calc
      s * ‖m‖ ≤ s * (1 / Real.sqrt s) := mul_le_mul_of_nonneg_left hn.le hs
      _ = Real.sqrt s := by
        have hsq := Real.sq_sqrt hs
        rw [mul_one_div]
        apply (div_eq_iff hr.ne').mpr
        nlinarith

/-- A uniform exterior Poisson bound. A generous explicit radius is used so that
no boundary regularity or limiting argument enters this deterministic estimate. -/
theorem neg_im_le_im_of_pastur_fixedPoint_outside_support
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (M : ℝ) (hM : ∀ x ∈ μ₀.support, |x| ≤ M)
    (s : ℝ) (hs : 0 ≤ s) (z m : ℂ) (hz : 0 < z.im) (hm : m.im ≤ 0)
    (hfix : m = cauchyTransform μ₀ (z - (s : ℂ) * m))
    (hout : M + 3 * Real.sqrt s + 1 < |z.re|) : -m.im ≤ z.im := by
  let w := z - (s : ℂ) * m
  have hw : 0 < w.im := pastur_shift_im_pos s hs hz hm
  have hshift := mul_norm_le_sqrt_of_pastur_fixedPoint μ₀ s hs z m hz hm hfix
  have hr := Real.sqrt_nonneg s
  have hnorm (x : ℝ) (hx : x ∈ μ₀.support) :
      2 * Real.sqrt s + 1 ≤ ‖w - (x : ℂ)‖ := by
    have hre : z.re = (w - (x : ℂ)).re + x + s * m.re := by
      simp [w, Complex.sub_re, Complex.mul_re]
    have htri : |z.re| ≤ ‖w - (x : ℂ)‖ + M + s * ‖m‖ := by
      calc
        |z.re| = |(w - (x : ℂ)).re + x + s * m.re| := congrArg abs hre
        _ ≤ |(w - (x : ℂ)).re| + |x| + |s * m.re| :=
          by
            have h1 := abs_add_le ((w - (x : ℂ)).re + x) (s * m.re)
            have h2 := abs_add_le (w - (x : ℂ)).re x
            linarith
        _ ≤ ‖w - (x : ℂ)‖ + M + s * ‖m‖ := by
          rw [abs_mul, abs_of_nonneg hs]
          gcongr
          · exact Complex.abs_re_le_norm _
          · exact hM x hx
          · exact Complex.abs_re_le_norm _
    linarith
  have hkernel (x : ℝ) (hx : x ∈ μ₀.support) :
      ‖(w - (x : ℂ))⁻¹‖ ^ 2 ≤ (s + 1)⁻¹ := by
    have hn := hnorm x hx
    have hsq : s + 1 ≤ ‖w - (x : ℂ)‖ ^ 2 := by
      have hroot := Real.sq_sqrt hs
      nlinarith [sq_nonneg (‖w - (x : ℂ)‖ - (2 * Real.sqrt s + 1))]
    rw [norm_inv, inv_pow]
    exact (inv_le_inv₀ (by nlinarith : 0 < ‖w - (x : ℂ)‖ ^ 2)
      (by positivity : 0 < s + 1)).mpr hsq
  have hsupport : ∀ᵐ x ∂μ₀, x ∈ μ₀.support := μ₀.support_mem_ae
  have hI : (∫ x : ℝ, ‖(w - (x : ℂ))⁻¹‖ ^ 2 ∂μ₀) ≤ (s + 1)⁻¹ := by
    calc
      _ ≤ ∫ _ : ℝ, (s + 1)⁻¹ ∂μ₀ := integral_mono_ae
        (integrable_norm_inv_sub_ofReal_sq μ₀ w hw) (integrable_const _)
        (hsupport.mono fun x hx => hkernel x hx)
      _ = _ := by simp
  have he := neg_im_cauchyTransform_eq_mul_integral_norm_inv_sub_ofReal_sq μ₀ w hw
  rw [← hfix] at he
  have hwi : w.im = z.im + s * (-m.im) := by
    simp [w, Complex.sub_im, Complex.mul_im]; ring
  have hbound := mul_le_mul_of_nonneg_left hI hw.le
  rw [← he] at hbound
  have hden : 0 < s + 1 := by positivity
  have hprod : (-m.im) * (s + 1) ≤ w.im :=
    (le_div_iff₀ hden).mp (by simpa only [div_eq_mul_inv] using hbound)
  rw [hwi] at hprod
  nlinarith

/-- The Cauchy transform of a probability satisfying Pastur has uniformly vanishing
Poisson density beyond an explicit compact interval. -/
theorem neg_im_cauchyTransform_le_im_of_pastur_outside_support
    (μ₀ μ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (M : ℝ) (hM : ∀ x ∈ μ₀.support, |x| ≤ M) (s : ℝ) (hs : 0 ≤ s)
    (hP : ∀ z : ℂ, 0 < z.im → cauchyTransform μ z =
      cauchyTransform μ₀ (z - (s : ℂ) * cauchyTransform μ z))
    (z : ℂ) (hz : 0 < z.im) (hout : M + 3 * Real.sqrt s + 1 < |z.re|) :
    -(cauchyTransform μ z).im ≤ z.im :=
  neg_im_le_im_of_pastur_fixedPoint_outside_support μ₀ M hM s hs z (cauchyTransform μ z)
    hz (im_cauchyTransform_neg μ z hz).le (hP z hz) hout

/-- A compact input forces an explicit compact enclosure of every probability
solution of the upper-half-plane Pastur equation. -/
theorem support_subset_Icc_of_pastur_fixedPoint
    (μ₀ μ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (M : ℝ) (hM : ∀ x ∈ μ₀.support, |x| ≤ M) (s : ℝ) (hs : 0 ≤ s)
    (hP : ∀ z : ℂ, 0 < z.im → cauchyTransform μ z =
      cauchyTransform μ₀ (z - (s : ℂ) * cauchyTransform μ z)) :
    μ.support ⊆ Icc (-(M + 3 * Real.sqrt s + 1)) (M + 3 * Real.sqrt s + 1) := by
  let B := M + 3 * Real.sqrt s + 1
  intro x hx
  by_contra hout
  have hxout : B < |x| := by
    apply lt_of_not_ge
    simpa only [abs_le, mem_Icc] using hout
  let U : Set ℝ := {y | B < |y|} ∩ ball x 1
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_abs).inter isOpen_ball
  have hxU : x ∈ U := ⟨hxout, mem_ball_self zero_lt_one⟩
  have hvol : (volume : Measure ℝ) U < ∞ :=
    (measure_mono (inter_subset_right.trans ball_subset_closedBall)).trans_lt
      (isCompact_closedBall x (1 : ℝ)).measure_lt_top
  have hz : μ U = 0 := measure_open_eq_zero_of_neg_im_cauchyTransform_le_mul μ hU hvol
      1 1 zero_lt_one (by
    intro y hy η hη _
    have hi : 0 < ((y : ℂ) + (η : ℂ) * Complex.I).im := by simpa using hη
    have ho : M + 3 * Real.sqrt s + 1 < |((y : ℂ) + (η : ℂ) * Complex.I).re| := by
      simpa using hy.1
    simpa using neg_im_cauchyTransform_le_im_of_pastur_outside_support
      μ₀ μ M hM s hs hP _ hi ho)
  exact (Measure.notMem_support_iff_exists.mpr ⟨U, hU.mem_nhds hxU, hz⟩) hx

/-- Compactness of the output is a consequence of Pastur's equation, not an extra premise. -/
theorem isCompact_support_of_pastur_fixedPoint
    (μ₀ μ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (hc₀ : IsCompact μ₀.support) (s : ℝ) (hs : 0 ≤ s)
    (hP : ∀ z : ℂ, 0 < z.im → cauchyTransform μ z =
      cauchyTransform μ₀ (z - (s : ℂ) * cauchyTransform μ z)) :
    IsCompact μ.support := by
  obtain ⟨M, hM⟩ := hc₀.isBounded.subset_closedBall (0 : ℝ)
  have hbound : ∀ x ∈ μ₀.support, |x| ≤ M := by
    intro x hx
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hM hx
  exact isCompact_Icc.of_isClosed_subset μ.isClosed_support
    (support_subset_Icc_of_pastur_fixedPoint μ₀ μ M hbound s hs hP)

/-- The exact semicircle-addition relation follows from a compact input
and the actual upper-half-plane Pastur equation, including `s=0`. -/
theorem semicircleAddition_of_pastur_fixedPoint
    (μ₀ μ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (hc₀ : IsCompact μ₀.support) (s : ℝ) (hs : 0 ≤ s)
    (hP : ∀ z : ℂ, 0 < z.im → cauchyTransform μ z =
      cauchyTransform μ₀ (z - (s : ℂ) * cauchyTransform μ z)) :
    SemicircleAddition μ₀ s μ :=
  semicircleAddition_of_pastur_fixedPoint_of_compact_support μ₀ μ hc₀
    (isCompact_support_of_pastur_fixedPoint μ₀ μ hc₀ s hs hP) s hs hP

end HeatFlow
