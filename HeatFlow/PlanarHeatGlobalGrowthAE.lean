module

public import HeatFlow.PlanarHeatGlobalGrowth
public import HeatFlow.PlanarStirlingTails
public import HeatFlow.PolynomialLogPotential

/-! Almost-sure global covariance-heat growth, Eq. (42). The squared exponential
bound holds everywhere; real-log potential statements explicitly exclude roots. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Polynomial
open scoped ENNReal Topology

namespace HeatFlow
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The source centered norm threshold. -/
def planarHeatNormUpperThreshold (N : Size) : ℝ :=
  ((N : ℝ) + 1) * ellipticHermiteNormSq N (N : ℕ) * Real.exp (Real.sqrt (N : ℝ))

theorem planarHeatNormUpperThreshold_pos (N : Size) : 0 < planarHeatNormUpperThreshold N := by
  unfold planarHeatNormUpperThreshold
  exact mul_pos (mul_pos (by positivity) (ellipticHermiteNormSq_pos N (N : ℕ))) (Real.exp_pos _)

/-- Exact source Markov tail; no approximation of the finite norm expectation. -/
theorem EllipticGaussian.planarHeatNorm_markov_tail
    {P : Measure Ω} {N : Size} {c₀ : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c₀ A) (hc₀ : ‖c₀‖ < 1) (c₁ : ℂ) (hc₁ : ‖c₁‖ < 1) :
    P.real {ω | planarHeatNormUpperThreshold N ≤ planarHeatCharpolyNormSq N c₀ c₁ (A ω)} ≤
      Real.exp (-Real.sqrt (N : ℝ)) := by
  have hi := hA.integrable_planarHeatCharpolyNormSq hc₀ c₁ hc₁
  have hn : 0 ≤ᵐ[P] (fun ω => planarHeatCharpolyNormSq N c₀ c₁ (A ω)) := by
    filter_upwards with ω
    exact integral_nonneg (fun z => sq_nonneg _)
  have hm := mul_meas_ge_le_integral_of_nonneg hn hi (planarHeatNormUpperThreshold N)
  apply (mul_le_mul_iff_right₀ (planarHeatNormUpperThreshold_pos N)).mp
  calc
    _ ≤ ∫ ω, planarHeatCharpolyNormSq N c₀ c₁ (A ω) ∂P := hm
    _ = ((N : ℝ) + 1) * ellipticHermiteNormSq N (N : ℕ) :=
      hA.integral_planarHeatCharpolyNormSq hc₀ c₁ hc₁
    _ = planarHeatNormUpperThreshold N * Real.exp (-Real.sqrt (N : ℝ)) := by
      simp only [planarHeatNormUpperThreshold, mul_assoc]
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The harmless rank factor contributes no exponential rate. -/
theorem tendsto_log_size_add_one_div_size :
    Tendsto (fun N : Size => Real.log ((N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 0) := by
  have hN := tendsto_real_size_atTop
  have hshift : Tendsto (fun N : Size => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun N => le_add_of_nonneg_right zero_le_one) hN
  have hlog := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp hshift
  simp only [Real.rpow_one] at hlog
  have hinv := tendsto_inv_atTop_zero.comp hN
  have hratio : Tendsto (fun N : Size => ((N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : Size => (1 : ℝ)) atTop (𝓝 1)).add hinv
    convert hh using 1
    · funext N
      have hn : (N : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
      dsimp only [Function.comp_def]
      field_simp
    · simp
  convert hlog.mul hratio using 1
  · funext N
    have hn : (N : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [Function.comp_def]
    field_simp
  · simp

/-- The full evaluation prefactor has logarithmic rate -1. -/
theorem tendsto_log_planarHeatEvaluationPrefactor (c : ℂ) (hc : ‖c‖ < 1) :
    Tendsto (fun N : Size => Real.log
      (planarHeatNormUpperThreshold N * (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹) / (N : ℝ))
      atTop (𝓝 (-1)) := by
  have hD : 0 < 1 - ‖c‖ ^ 2 := by simpa using ellipticScalar_discriminant_pos 1 c hc
  have hs : 0 < Real.sqrt (1 - ‖c‖ ^ 2) := Real.sqrt_pos.mpr hD
  have hinv : Tendsto (fun N : Size => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_real_size_atTop
  have hconst : Tendsto (fun N : Size => Real.log ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹) / (N : ℝ))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul
      (Real.log ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹))
  have he (N : Size) : Real.log
      (planarHeatNormUpperThreshold N * (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹) / (N : ℝ) =
      Real.log ((N : ℝ) + 1) / (N : ℝ) +
      Real.log (ellipticHermiteNormSq N (N : ℕ)) / (N : ℝ) +
      Real.sqrt (N : ℝ) / (N : ℝ) + Real.log ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹) / (N : ℝ) := by
    rw [Real.log_mul (planarHeatNormUpperThreshold_pos N).ne' (inv_ne_zero hs.ne'),
      planarHeatNormUpperThreshold,
      Real.log_mul (mul_pos (by positivity) (ellipticHermiteNormSq_pos N (N : ℕ))).ne'
        (Real.exp_ne_zero _),
      Real.log_mul (by positivity) (ellipticHermiteNormSq_pos N (N : ℕ)).ne', Real.log_exp]
    ring
  simp_rw [he]
  simpa only [zero_add, add_zero] using
    (((tendsto_log_size_add_one_div_size.add tendsto_log_ellipticHermiteNormSq_top).add
      tendsto_sqrt_div_size).add hconst)

/-- One almost-sure centered norm bound for any coupling of the marginals. -/
theorem ae_eventually_planarHeatNorm_lt_threshold
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c₀ c₁ : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c₀ (A N)) (hc₀ : ‖c₀‖ < 1) (hc₁ : ‖c₁‖ < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ N : Size in atTop,
      planarHeatCharpolyNormSq N c₀ c₁ (A N ω) < planarHeatNormUpperThreshold N := by
  let _ : IsProbabilityMeasure (P.map (A 1)) :=
    (hA 1).map_eq_finiteEllipticGaussianLaw.symm ▸ finiteEllipticGaussianLaw_probability 1 1 c₀
  let _ : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map (hA 1).measurable.aemeasurable
  have htail (n : ℕ) : P {ω | planarHeatNormUpperThreshold (Nat.succPNat n) ≤
      planarHeatCharpolyNormSq (Nat.succPNat n) c₀ c₁ (A (Nat.succPNat n) ω)} ≤
      ENNReal.ofReal (Real.exp (-Real.sqrt (((n+1 : ℕ) : ℝ)))) := by
    rw [← ofReal_measureReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.succPNat_coe, Nat.succ_eq_add_one] using
      (hA (Nat.succPNat n)).planarHeatNorm_markov_tail hc₀ c₁ hc₁)
  have ht : (∑' n : ℕ, P {ω | planarHeatNormUpperThreshold (Nat.succPNat n) ≤
      planarHeatCharpolyNormSq (Nat.succPNat n) c₀ c₁ (A (Nat.succPNat n) ω)}) ≠ ∞ :=
    ne_top_of_le_ne_top tsum_ofReal_exp_neg_sqrt_succ_ne_top (tsum_le_tsum htail)
  filter_upwards [ae_eventually_notMem ht] with ω hω
  have hh := OrderIso.pnatIsoNat.tendsto_atTop.eventually hω
  change ∀ᶠ N : Size in atTop, ω ∉ {ω | planarHeatNormUpperThreshold (Nat.succPNat N.natPred) ≤
    planarHeatCharpolyNormSq (Nat.succPNat N.natPred) c₀ c₁ (A (Nat.succPNat N.natPred) ω)} at hh
  filter_upwards [hh] with N hN
  change ¬ planarHeatNormUpperThreshold (Nat.succPNat N.natPred) ≤
    planarHeatCharpolyNormSq (Nat.succPNat N.natPred) c₀ c₁ (A (Nat.succPNat N.natPred) ω) at hN
  rw [PNat.succPNat_natPred] at hN
  exact lt_of_not_ge hN

/-- Deterministic evaluation control for the exact covariance-heat polynomial. -/
theorem planarHeatCharpoly_eval_norm_sq_le (N : Size) (c₀ c₁ : ℂ) (hc₁ : ‖c₁‖ < 1)
    (A : Mat N) (z : ℂ) :
    ‖(covarianceHeat N c₀ c₁ A.charpoly).eval z‖ ^ 2 ≤
      planarHeatCharpolyNormSq N c₀ c₁ A *
        ((Real.sqrt (1 - ‖c₁‖ ^ 2))⁻¹ *
          Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c₁ 0 z)) :=
  norm_sq_polynomial_eval_le_planarGaussian N c₁ hc₁
    (covarianceHeat N c₀ c₁ A.charpoly) z

/-- Eq. (42) as a squared exponential bound holding simultaneously on the whole plane,
including polynomial roots, on one event of full measure. -/
theorem ae_planarHeat_global_squared_exp_bound
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c₀ c₁ : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c₀ (A N)) (hc₀ : ‖c₀‖ < 1) (hc₁ : ‖c₁‖ < 1) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : Size in atTop, ∀ z : ℂ,
      ‖(covarianceHeat N c₀ c₁ (A N ω).charpoly).eval z‖ ^ 2 ≤
        Real.exp (2 * (N : ℝ) * (planarEllipseQuadraticPotential c₁ z + ε)) := by
  filter_upwards [ae_eventually_planarHeatNorm_lt_threshold P A c₀ c₁ hA hc₀ hc₁] with ω hω
  intro ε hε
  have hlim := (tendsto_log_planarHeatEvaluationPrefactor c₁ hc₁).eventually
    (gt_mem_nhds (show (-1 : ℝ) < -1 + 2 * ε by linarith))
  have hD : 0 < 1 - ‖c₁‖ ^ 2 := by simpa using ellipticScalar_discriminant_pos 1 c₁ hc₁
  have hs : 0 < (Real.sqrt (1 - ‖c₁‖ ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hD)
  filter_upwards [hω, hlim] with N hR hC
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.pos
  have hcoef : planarHeatNormUpperThreshold N * (Real.sqrt (1 - ‖c₁‖ ^ 2))⁻¹ ≤
      Real.exp ((N : ℝ) * (-1 + 2 * ε)) := by
    apply (Real.log_le_iff_le_exp (mul_pos (planarHeatNormUpperThreshold_pos N) hs)).mp
    have hh := (div_le_iff₀ hN).mp hC.le
    simpa only [mul_comm] using hh
  intro z
  calc
    _ ≤ planarHeatCharpolyNormSq N c₀ c₁ (A N ω) *
        ((Real.sqrt (1 - ‖c₁‖ ^ 2))⁻¹ *
          Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c₁ 0 z)) :=
      planarHeatCharpoly_eval_norm_sq_le N c₀ c₁ hc₁ (A N ω) z
    _ ≤ planarHeatNormUpperThreshold N *
        ((Real.sqrt (1 - ‖c₁‖ ^ 2))⁻¹ *
          Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c₁ 0 z)) :=
      mul_le_mul_of_nonneg_right hR.le (mul_nonneg hs.le (Real.exp_pos _).le)
    _ = (planarHeatNormUpperThreshold N * (Real.sqrt (1 - ‖c₁‖ ^ 2))⁻¹) *
        Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c₁ 0 z) := by ring
    _ ≤ Real.exp ((N : ℝ) * (-1 + 2 * ε)) *
        Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c₁ 0 z) :=
      mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      unfold planarEllipseQuadraticPotential
      ring

/-- The normalized real-log potential version explicitly excludes roots. -/
theorem ae_planarHeat_global_logPotential_upper
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c₀ c₁ : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c₀ (A N)) (hc₀ : ‖c₀‖ < 1) (hc₁ : ‖c₁‖ < 1) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : Size in atTop, ∀ z : ℂ,
      (covarianceHeat N c₀ c₁ (A N ω).charpoly).eval z ≠ 0 →
        polynomialLogPotential N (covarianceHeat N c₀ c₁ (A N ω).charpoly) z ≤
          planarEllipseQuadraticPotential c₁ z + ε := by
  filter_upwards [ae_planarHeat_global_squared_exp_bound P A c₀ c₁ hA hc₀ hc₁] with ω hω
  intro ε hε
  filter_upwards [hω ε hε] with N hN
  intro z hz
  have hsize : 0 < (N : ℝ) := by exact_mod_cast N.pos
  have hnorm : 0 < ‖(covarianceHeat N c₀ c₁ (A N ω).charpoly).eval z‖ := norm_pos_iff.mpr hz
  have hh := (Real.log_le_iff_le_exp (sq_pos_of_pos hnorm)).mpr (hN z)
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have he : Real.log ‖(covarianceHeat N c₀ c₁ (A N ω).charpoly).eval z‖ / (N : ℝ) ≤
      planarEllipseQuadraticPotential c₁ z + ε := by
    apply (div_le_iff₀ hsize).mpr
    nlinarith
  simpa only [polynomialLogPotential, div_eq_mul_inv, mul_comm] using he

end HeatFlow

