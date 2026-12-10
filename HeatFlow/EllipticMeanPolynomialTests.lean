module

public import HeatFlow.EllipticMeanWeakLimit

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace HeatFlow

private theorem norm_re_pow_le (z : ℂ) (k : ℕ) : ‖(z ^ k).re‖ ≤ ‖z‖ ^ k := by
  rw [Real.norm_eq_abs, ← norm_pow]
  exact Complex.abs_re_le_norm _

private theorem integrable_norm_pow_mul_gaussian (k : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ k * Real.exp (-(1/4 : ℝ) * ‖z‖ ^ 2)) := by
  let C := 1 + (k.factorial : ℝ) * 8 ^ k
  apply ((integrable_exp_neg_mul_complex_norm_sq (1/8) (by positivity)).const_mul C).mono'
    (by fun_prop)
  filter_upwards with z
  have hp : ‖z‖ ^ k ≤ 1 + (‖z‖ ^ 2) ^ k := by
    by_cases h : ‖z‖ ≤ 1
    · exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · apply le_trans _ (le_add_of_nonneg_left zero_le_one)
      rw [← pow_mul]
      exact pow_le_pow_right₀ (le_of_not_ge h) (by omega)
  have hfact : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hexp := (div_le_iff₀ hfact).1
    (Real.pow_div_factorial_le_exp (‖z‖ ^ 2 / 8) (show 0 ≤ ‖z‖ ^ 2 / 8 by positivity) k)
  have hexp' : (‖z‖ ^ 2) ^ k ≤ (k.factorial : ℝ) * 8 ^ k * Real.exp (‖z‖ ^ 2 / 8) := by
    rw [div_pow] at hexp
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 ^ k)).1 hexp
    convert h using 1
    ring
  have hone : 1 ≤ Real.exp (‖z‖ ^ 2 / 8) := Real.one_le_exp (by positivity)
  have hpower : ‖z‖ ^ k ≤ C * Real.exp (‖z‖ ^ 2 / 8) := by
    apply hp.trans
    dsimp [C]
    rw [add_mul, one_mul]
    exact add_le_add hone hexp'
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (C * Real.exp (‖z‖ ^ 2 / 8)) * Real.exp (-(1/4 : ℝ) * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hpower (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem ellipse_one_norm_le_two (c : ℂ) (hc : ‖c‖ < 1) {z : ℂ}
    (hz : z ∈ ellipse 1 c) : ‖z‖ ≤ 2 := by
  rw [ellipse_eq_image_closedBall] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' : ‖w‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hw
  rw [ellipseCLM_apply]
  simp only [Real.sqrt_one, Complex.ofReal_one, one_mul, div_one]
  calc
    _ ≤ ‖w‖ + ‖c * star w‖ := norm_add_le _ _
    _ ≤ 2 := by
      rw [norm_mul, norm_star]
      nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (norm_nonneg w)]

private theorem density_polynomial_majorant (c : ℂ) (hc : ‖c‖ < 1) (k : ℕ) :
    ∃ B : ℂ → ℝ, Integrable B ∧ ∀ N z, ‖z‖ ^ k * ellipticMeanSpectrumDensity N c z ≤ B z := by
  let C := (Real.pi * (1 - ‖c‖ ^ 2))⁻¹
  let A := (Real.pi * Real.sqrt (1 - ‖c‖ ^ 2) *
    Real.sqrt (1 - ‖c‖ ^ 2 * (1/8 : ℝ) ^ 2))⁻¹
  let s := closedBall (0 : ℂ) 6
  let B : ℂ → ℝ := s.indicator (fun _ => 6 ^ k * C) +
    (fun z => (A * Real.exp (Real.log 8)) *
      (‖z‖ ^ k * Real.exp (-(1/4 : ℝ) * ‖z‖ ^ 2)))
  have hA : 0 ≤ A := by unfold A; positivity
  have hC : 0 ≤ C := by
    apply inv_nonneg.mpr
    apply mul_nonneg Real.pi_pos.le
    nlinarith [norm_nonneg c]
  have hcomp : IsCompact s := isCompact_closedBall _ _
  have hI : Integrable B := by
    apply Integrable.add
    · exact (integrableOn_const (C := 6 ^ k * C) hcomp.measure_lt_top.ne).integrable_indicator
        hcomp.isClosed.measurableSet
    · exact (integrable_norm_pow_mul_gaussian k).const_mul _
  refine ⟨B, hI, ?_⟩
  intro N z
  by_cases hz : z ∈ s
  · change _ ≤ s.indicator (fun _ => 6 ^ k * C) z + _
    rw [Set.indicator_of_mem hz]
    have hz' : ‖z‖ ≤ 6 := by simpa only [s, mem_closedBall, dist_zero_right] using hz
    have hh := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz' k)
      (ellipticMeanSpectrumDensity_le_ellipseDensity N c z hc)
      (ellipticMeanSpectrumDensity_nonneg _ _ _) (by positivity : 0 ≤ (6 : ℝ) ^ k)
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · have hz' : 6 < ‖z‖ := by simpa [s, mem_closedBall, dist_zero_right] using hz
    have hlog : Real.log 8 ≤ 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hrate : Real.log 8 - ‖z‖ ^ 2 / 4 ≤ 0 := by nlinarith
    let t : ℝ≥0 := 1/8
    have ht1 : t ≤ 1 := (div_le_one (by norm_num : (0 : ℝ≥0) < 8)).mpr (by norm_num)
    have hbound := ellipticMeanSpectrumDensity_le_tilt N c z hc t (by norm_num [t]) ht1
    change ellipticMeanSpectrumDensity N c z ≤ A * Real.exp ((N : ℝ) *
      (ellipticMehlerExponent c z (1/8) - ellipticScalarQuadratic 1 c 0 z - Real.log (1/8))) at hbound
    have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ (N : ℕ) from N.pos)
    have hE := ellipticMehlerRate_one_eighth_le c z hc
    have harg : (N : ℝ) *
        (ellipticMehlerExponent c z (1/8) - ellipticScalarQuadratic 1 c 0 z - Real.log (1/8)) ≤
          Real.log 8 - ‖z‖ ^ 2 / 4 := by
      exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hN) (neg_nonneg.mpr hrate)])
    change _ ≤ s.indicator (fun _ => 6 ^ k * C) z + _
    rw [Set.indicator_of_notMem hz, zero_add]
    calc
      _ ≤ ‖z‖ ^ k * (A * Real.exp (Real.log 8 - ‖z‖ ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left (hbound.trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hA)) (by positivity)
      _ = _ := by
        rw [show Real.log 8 - ‖z‖ ^ 2 / 4 = Real.log 8 + (-(1/4 : ℝ) * ‖z‖ ^ 2) by ring,
          Real.exp_add]
        ring

private theorem density_tendsto_zero_large (c : ℂ) (hc : ‖c‖ < 1)
    {z : ℂ} (hz : 6 < ‖z‖) :
    Tendsto (fun N : Size => ellipticMeanSpectrumDensity N c z) atTop (𝓝 0) := by
  let t : ℝ≥0 := 1/8
  let E := ellipticMehlerExponent c z (1/8) - ellipticScalarQuadratic 1 c 0 z - Real.log (1/8)
  have hE : E < 0 := by
    have h := ellipticMehlerRate_one_eighth_le c z hc
    have hlog : Real.log 8 ≤ 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    dsimp only [E]
    nlinarith
  let A := (Real.pi * Real.sqrt (1 - ‖c‖ ^ 2) *
    Real.sqrt (1 - ‖c‖ ^ 2 * (t : ℝ) ^ 2))⁻¹
  have h := (Real.tendsto_exp_atBot.comp (tendsto_real_size_atTop.atTop_mul_const_of_neg hE)).const_mul A
  have ht1 : t ≤ 1 := (div_le_one (by norm_num : (0 : ℝ≥0) < 8)).mpr (by norm_num)
  apply squeeze_zero (fun N => ellipticMeanSpectrumDensity_nonneg N c z)
    (fun N => ellipticMeanSpectrumDensity_le_tilt N c z hc t (by norm_num [t]) ht1)
  have htR : (t : ℝ) = 1 / 8 := by norm_num [t]
  exact htR ▸ (by simpa only [Function.comp_apply, mul_zero, A, E, htR] using h)

private theorem density_test_eq_integral (N : Size) (c : ℂ) (hc : ‖c‖ < 1) (f : ℂ → ℝ) :
    (∫ z, f z ∂ellipticMeanSpectrumMeasure N c) =
      ∫ z, ellipticMeanSpectrumDensity N c z * f z := by
  rw [ellipticMeanSpectrumMeasure_eq_withDensity N c hc]
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_ellipticMeanSpectrumDensity N c).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (ellipticMeanSpectrumDensity_nonneg N c _), smul_eq_mul]

/-- Real parts of all holomorphic polynomials' monomials are integrable in
the actual finite planar mean laws. -/
theorem integrable_re_pow_ellipticMeanSpectrumMeasure (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (k : ℕ) : Integrable (fun z : ℂ => (z ^ k).re) (ellipticMeanSpectrumMeasure N c) := by
  obtain ⟨B, hB, hdom⟩ := density_polynomial_majorant c hc k
  rw [ellipticMeanSpectrumMeasure_eq_withDensity N c hc,
    integrable_withDensity_iff_integrable_smul'
      (continuous_ellipticMeanSpectrumDensity N c).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (ellipticMeanSpectrumDensity_nonneg N c _), smul_eq_mul]
  apply hB.mono' (((continuous_ellipticMeanSpectrumDensity N c).mul
    (Complex.continuous_re.comp (continuous_id.pow k))).aestronglyMeasurable)
  filter_upwards with z
  change ‖ellipticMeanSpectrumDensity N c z * (z ^ k).re‖ ≤ B z
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ellipticMeanSpectrumDensity_nonneg _ _ _)]
  exact (mul_le_mul_of_nonneg_left (norm_re_pow_le z k)
    (ellipticMeanSpectrumDensity_nonneg _ _ _)).trans (by simpa only [mul_comm] using hdom N z)

/-- Polynomial moments of the planar mean laws converge to the corresponding
moments of the actual uniform ellipse. Gaussian exterior domination upgrades
the checked weak convergence to these real parts of holomorphic monomials. -/
theorem tendsto_integral_re_pow_ellipticMeanSpectrumMeasure (c : ℂ) (hc : ‖c‖ < 1)
    (k : ℕ) :
    Tendsto (fun N : Size => ∫ z : ℂ, (z ^ k).re ∂ellipticMeanSpectrumMeasure N c)
      atTop (𝓝 (∫ z : ℂ, (z ^ k).re ∂ellipticMeasure 1 c)) := by
  let χ (z : ℂ) : ℝ := max 0 (min 1 (7 - ‖z‖))
  have hχ0 (z : ℂ) : 0 ≤ χ z := le_max_left _ _
  have hχ1 (z : ℂ) : χ z ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hχone (z : ℂ) (hz : ‖z‖ ≤ 6) : χ z = 1 := by
    unfold χ
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  have hχzero (z : ℂ) (hz : 7 ≤ ‖z‖) : χ z = 0 := by
    unfold χ
    apply max_eq_left
    exact (min_le_right _ _).trans (by linarith)
  have hχc : Continuous χ := by unfold χ; fun_prop
  let g (z : ℂ) : ℝ := χ z * (z ^ k).re
  have hg : Continuous g := hχc.mul (Complex.continuous_re.comp (continuous_id.pow k))
  have hgn (z : ℂ) : ‖g z‖ ≤ (7 : ℝ) ^ k := by
    by_cases hz : 7 ≤ ‖z‖
    · simp [g, hχzero z hz]
    · rw [show g z = χ z * (z ^ k).re from rfl, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (hχ0 z)]
      calc
        _ ≤ 1 * ‖(z ^ k).re‖ := mul_le_mul_of_nonneg_right (hχ1 z) (norm_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact (norm_re_pow_le z k).trans (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hz) _)
  let b : ℂ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * (7 : ℝ) ^ k)
    (fun x y => by
      change dist (g x) (g y) ≤ _
      rw [dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hgn x) (hgn y)))
  have hb := weakly_ellipticMeanSpectrumMeasure c hc b
  have heq : (∫ z, b z ∂ellipticMeasure 1 c) = ∫ z : ℂ, (z ^ k).re ∂ellipticMeasure 1 c := by
    apply integral_congr_ae
    have hs : ∀ᵐ z ∂ellipticMeasure 1 c, z ∈ ellipse 1 c :=
      mem_ae_iff.mpr (ellipticMeasure_compl_ellipse 1 c)
    filter_upwards [hs] with z hz
    change g z = _
    rw [show g z = χ z * (z ^ k).re from rfl,
      hχone z ((ellipse_one_norm_le_two c hc hz).trans (by norm_num)), one_mul]
  rw [heq] at hb
  obtain ⟨B, hB, hdom⟩ := density_polynomial_majorant c hc k
  let F (N : Size) (z : ℂ) := ellipticMeanSpectrumDensity N c z * ((1 - χ z) * (z ^ k).re)
  have hF : Tendsto (fun N => ∫ z, F N z) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := (atTop : Filter Size)) (F := F) (f := fun _ => (0 : ℝ)) B
      (Eventually.of_forall fun N =>
        ((continuous_ellipticMeanSpectrumDensity N c).mul
          ((continuous_const.sub hχc).mul
            (Complex.continuous_re.comp (continuous_id.pow k)))).aestronglyMeasurable)
      (Eventually.of_forall fun N => Eventually.of_forall fun z => by
        change ‖F N z‖ ≤ B z
        have hq (z : ℂ) : 0 ≤ 1 - χ z := sub_nonneg.mpr (hχ1 z)
        rw [show F N z = _ from rfl, norm_mul, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (ellipticMeanSpectrumDensity_nonneg _ _ _),
          Real.norm_eq_abs, abs_of_nonneg (hq z)]
        have hw : (1 - χ z) * ‖(z ^ k).re‖ ≤ ‖z‖ ^ k := by
          exact (mul_le_of_le_one_left (norm_nonneg _)
            (sub_le_self _ (hχ0 z))).trans (norm_re_pow_le z k)
        exact (mul_le_mul_of_nonneg_left hw (ellipticMeanSpectrumDensity_nonneg _ _ _)).trans
          (by simpa only [mul_comm] using hdom N z))
      hB (Eventually.of_forall fun z => by
        by_cases hz : ‖z‖ ≤ 6
        · simp [F, hχone z hz]
        · simpa only [zero_mul, Function.comp_def, F] using
            (density_tendsto_zero_large c hc (lt_of_not_ge hz)).mul_const
              ((1 - χ z) * (z ^ k).re))
    simpa only [integral_zero] using h
  have hdiff (N : Size) :
      (∫ z, b z ∂ellipticMeanSpectrumMeasure N c) + (∫ z, F N z) =
        ∫ z : ℂ, (z ^ k).re ∂ellipticMeanSpectrumMeasure N c := by
    let μ := ellipticMeanSpectrumMeasure N c
    let : IsProbabilityMeasure μ := isProbabilityMeasure_ellipticMeanSpectrumMeasure N c hc
    have hi : Integrable (fun z => (z ^ k).re) μ := integrable_re_pow_ellipticMeanSpectrumMeasure N c hc k
    have hbi : Integrable (fun z => b z) μ := b.integrable (μ := μ)
    have he (z : ℂ) : (z ^ k).re - b z = (1 - χ z) * (z ^ k).re := by
      change (z ^ k).re - χ z * (z ^ k).re = _
      ring
    have hh : (∫ z, F N z) =
        ∫ z, (z ^ k).re - b z ∂μ := by
      simp_rw [he]
      exact (density_test_eq_integral N c hc _).symm
    rw [hh, integral_sub hi hbi]
    ring
  have ht := hb.add hF
  simpa only [hdiff, add_zero, Pi.add_apply] using ht

end HeatFlow
