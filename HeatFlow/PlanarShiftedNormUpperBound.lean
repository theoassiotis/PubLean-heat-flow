module

public import HeatFlow.PlanarShiftedNormLowerBound
public import HeatFlow.EllipticActualCharpolyMoment
public import HeatFlow.WeightedNormTransfer
public import HeatFlow.PlanarStirlingTails
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! Actual expected shifted characteristic-polynomial norm bound in Proposition 4.3.
Only one-size Gaussian marginals are used; no coupling or independence assumption enters. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The literal random statistic `J_N(u)` with the source's shift `(1-v)u`. -/
def planarShiftedCharpolyNormSq (N : Size) (v : ℝ) (c u : ℂ) (A : Mat N) : ℝ :=
  planarShiftedPolynomialNormSq N v c (((1 - v : ℝ) : ℂ) * u) A.charpoly

/-- Actual product integrability, derived from the pointwise moment estimate and Eq. (33). -/
theorem EllipticGaussian.integrable_charpoly_norm_sq_shifted_prod
    {P : Measure Ω} {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1) (a : ℂ) :
    Integrable (fun p : Ω × ℂ => ‖(A p.1).charpoly.eval p.2‖ ^ 2)
      (P.prod (planarShiftedGaussianLaw N v c a)) := by
  let _ : IsProbabilityMeasure (P.map A) :=
    hA.map_eq_finiteEllipticGaussianLaw.symm ▸ finiteEllipticGaussianLaw_probability N 1 c
  let _ : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map hA.measurable.aemeasurable
  have h1 : ‖c‖ < 1 := hc.trans hv
  let μ := planarShiftedGaussianLaw N v c a
  let f := fun p : Ω × ℂ => ‖(A p.1).charpoly.eval p.2‖ ^ 2
  have hf : Measurable f := hA.measurable_charpoly_eval_norm_sq
  have hmean : Integrable (fun z => ∫ ω, f (ω,z) ∂P) μ := by
    apply ((integrable_planarShiftedGaussian_exp_quadratic N v c a hc hv).const_mul
      (ellipticHermiteNormSq N (N : ℕ) * (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹)).mono'
      hf.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
    exact hA.charpoly_secondMoment_le_mehler h1 z
  apply (integrable_prod_iff' hf.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun z => (hA.charpoly_secondMoment h1 z).1)
  · convert hmean using 1
    funext z
    apply integral_congr_ae
    filter_upwards with ω
    exact Real.norm_of_nonneg (sq_nonneg _)

/-- The shifted Gaussian norm is an actual integrable random variable. -/
theorem EllipticGaussian.integrable_shiftedPolynomialNormSq_charpoly
    {P : Measure Ω} {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1) (a : ℂ) :
    Integrable (fun ω => planarShiftedPolynomialNormSq N v c a (A ω).charpoly) P :=
  (hA.integrable_charpoly_norm_sq_shifted_prod v hc hv a).integral_prod_left

/-- Finite expected shifted Gaussian norm bound, with arbitrary literal shift `a`. -/
theorem EllipticGaussian.integral_shiftedPolynomialNormSq_charpoly_le
    {P : Measure Ω} {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1) (a : ℂ) :
    (∫ ω, planarShiftedPolynomialNormSq N v c a (A ω).charpoly ∂P) ≤
      ellipticHermiteNormSq N (N : ℕ) / (1 - v) *
        Real.exp ((N : ℝ) * ‖a‖ ^ 2 / (1 - v)) := by
  let _ : IsProbabilityMeasure (P.map A) :=
    hA.map_eq_finiteEllipticGaussianLaw.symm ▸ finiteEllipticGaussianLaw_probability N 1 c
  let _ : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map hA.measurable.aemeasurable
  have h1 : ‖c‖ < 1 := hc.trans hv
  have hprod := hA.integrable_charpoly_norm_sq_shifted_prod v hc hv a
  have hmean := hprod.integral_prod_right
  have hexp := (integrable_planarShiftedGaussian_exp_quadratic N v c a hc hv).const_mul
    (ellipticHermiteNormSq N (N : ℕ) * (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹)
  have hD : 0 < 1 - ‖c‖ ^ 2 := by
    simpa using ellipticScalar_discriminant_pos 1 c h1
  change (∫ ω, ∫ z, ‖(A ω).charpoly.eval z‖ ^ 2
    ∂planarShiftedGaussianLaw N v c a ∂P) ≤ _
  rw [integral_integral_swap hprod]
  calc
    _ ≤ ∫ z : ℂ, (ellipticHermiteNormSq N (N : ℕ) * (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹) *
        Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c 0 z)
          ∂planarShiftedGaussianLaw N v c a :=
      integral_mono hmean hexp (fun z => hA.charpoly_secondMoment_le_mehler h1 z)
    _ = _ := by
      rw [integral_const_mul, integral_planarShiftedGaussian_exp_quadratic N v c a hc hv]
      have hs : Real.sqrt (1 - ‖c‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
      field_simp

/-- Proposition 4.3's exact finite expected norm estimate for `J_N(u)`. -/
theorem EllipticGaussian.integral_planarShiftedCharpolyNormSq_le
    {P : Measure Ω} {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1) (u : ℂ) :
    (∫ ω, planarShiftedCharpolyNormSq N v c u (A ω) ∂P) ≤
      ellipticHermiteNormSq N (N : ℕ) / (1 - v) *
        Real.exp ((N : ℝ) * (1 - v) * ‖u‖ ^ 2) := by
  have hbound := hA.integral_shiftedPolynomialNormSq_charpoly_le v hc hv
    (((1 - v : ℝ) : ℂ) * u)
  have hδ : 0 < 1 - v := sub_pos.mpr hv
  have he : (N : ℝ) * ‖((1 - v : ℝ) : ℂ) * u‖ ^ 2 / (1 - v) =
      (N : ℝ) * (1 - v) * ‖u‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, mul_pow]
    field_simp
  simpa only [planarShiftedCharpolyNormSq, he] using hbound

/-- Source Markov threshold: the expected bound times `exp(sqrt N)`. -/
def planarShiftedNormUpperThreshold (N : Size) (v : ℝ) (u : ℂ) : ℝ :=
  ellipticHermiteNormSq N (N : ℕ) / (1 - v) *
    Real.exp ((N : ℝ) * (1 - v) * ‖u‖ ^ 2 + Real.sqrt (N : ℝ))

theorem planarShiftedNormUpperThreshold_pos (N : Size) (v : ℝ) (hv : v < 1) (u : ℂ) :
    0 < planarShiftedNormUpperThreshold N v u :=
  mul_pos (div_pos (ellipticHermiteNormSq_pos N (N : ℕ)) (sub_pos.mpr hv)) (Real.exp_pos _)

/-- Exact summable real-probability tail from the actual finite expected norm. -/
theorem EllipticGaussian.planarShiftedNorm_markov_tail
    {P : Measure Ω} {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1) (u : ℂ) :
    P.real {ω | planarShiftedNormUpperThreshold N v u ≤ planarShiftedCharpolyNormSq N v c u (A ω)} ≤
      Real.exp (-Real.sqrt (N : ℝ)) := by
  have hi := hA.integrable_shiftedPolynomialNormSq_charpoly v hc hv (((1-v : ℝ) : ℂ) * u)
  have hn : 0 ≤ᵐ[P] (fun ω => planarShiftedCharpolyNormSq N v c u (A ω)) := by
    filter_upwards with ω
    exact integral_nonneg (fun z => sq_nonneg _)
  have hm := mul_meas_ge_le_integral_of_nonneg hn hi (planarShiftedNormUpperThreshold N v u)
  apply (mul_le_mul_iff_right₀ (planarShiftedNormUpperThreshold_pos N v hv u)).mp
  calc
    _ ≤ ∫ ω, planarShiftedCharpolyNormSq N v c u (A ω) ∂P := hm
    _ ≤ ellipticHermiteNormSq N (N : ℕ) / (1-v) *
        Real.exp ((N : ℝ) * (1-v) * ‖u‖ ^ 2) :=
      hA.integral_planarShiftedCharpolyNormSq_le v hc hv u
    _ = planarShiftedNormUpperThreshold N v u * Real.exp (-Real.sqrt (N : ℝ)) := by
      simp only [planarShiftedNormUpperThreshold, mul_assoc]
      rw [← Real.exp_add]
      congr 1
      congr 1
      ring

/-- The deterministic logarithmic threshold has the exact desired upper rate. -/
theorem tendsto_log_planarShiftedNormUpperThreshold (v : ℝ) (hv : v < 1) (u : ℂ) :
    Tendsto (fun N : Size => Real.log (planarShiftedNormUpperThreshold N v u) / (N : ℝ))
      atTop (𝓝 (-1 + (1-v) * ‖u‖ ^ 2)) := by
  have hinv : Tendsto (fun N : Size => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_real_size_atTop
  have hrest : Tendsto (fun N : Size => Real.log (1-v) / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (Real.log (1-v))
  have he (N : Size) : Real.log (planarShiftedNormUpperThreshold N v u) / (N : ℝ) =
      Real.log (ellipticHermiteNormSq N (N : ℕ)) / (N : ℝ) -
      Real.log (1-v) / (N : ℝ) + (1-v) * ‖u‖ ^ 2 + Real.sqrt (N : ℝ) / (N : ℝ) := by
    have hκ := (ellipticHermiteNormSq_pos N (N : ℕ)).ne'
    have hδ := (sub_pos.mpr hv).ne'
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
    rw [planarShiftedNormUpperThreshold, Real.log_mul (div_ne_zero hκ hδ) (Real.exp_ne_zero _),
      Real.log_div hκ hδ, Real.log_exp]
    field_simp
    ring
  simp_rw [he]
  simpa only [sub_zero, add_zero] using
    ((tendsto_log_ellipticHermiteNormSq_top.sub hrest).add
      (tendsto_const_nhds : Tendsto (fun _ : Size => (1-v) * ‖u‖ ^ 2) atTop
        (𝓝 ((1-v) * ‖u‖ ^ 2)))).add tendsto_sqrt_div_size

/-- First Borel--Cantelli for arbitrary coupling of the prescribed matrix marginals. -/
theorem ae_eventually_planarShiftedNorm_lt_threshold
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c (A N))
    (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1) (u : ℂ) :
    ∀ᵐ ω ∂P, ∀ᶠ N : Size in atTop,
      planarShiftedCharpolyNormSq N v c u (A N ω) < planarShiftedNormUpperThreshold N v u := by
  let _ : IsProbabilityMeasure (P.map (A 1)) :=
    (hA 1).map_eq_finiteEllipticGaussianLaw.symm ▸ finiteEllipticGaussianLaw_probability 1 1 c
  let _ : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map (hA 1).measurable.aemeasurable
  have htail (n : ℕ) : P {ω | planarShiftedNormUpperThreshold (Nat.succPNat n) v u ≤
      planarShiftedCharpolyNormSq (Nat.succPNat n) v c u (A (Nat.succPNat n) ω)} ≤
      ENNReal.ofReal (Real.exp (-Real.sqrt (((n+1 : ℕ) : ℝ)))) := by
    rw [← ofReal_measureReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.succPNat_coe, Nat.succ_eq_add_one] using
      (hA (Nat.succPNat n)).planarShiftedNorm_markov_tail v hc hv u)
  have ht : (∑' n : ℕ, P {ω | planarShiftedNormUpperThreshold (Nat.succPNat n) v u ≤
      planarShiftedCharpolyNormSq (Nat.succPNat n) v c u (A (Nat.succPNat n) ω)}) ≠ ∞ :=
    ne_top_of_le_ne_top tsum_ofReal_exp_neg_sqrt_succ_ne_top (tsum_le_tsum htail)
  filter_upwards [ae_eventually_notMem ht] with ω hω
  have hh := OrderIso.pnatIsoNat.tendsto_atTop.eventually hω
  change ∀ᶠ N : Size in atTop, ω ∉ {ω | planarShiftedNormUpperThreshold (Nat.succPNat N.natPred) v u ≤
    planarShiftedCharpolyNormSq (Nat.succPNat N.natPred) v c u (A (Nat.succPNat N.natPred) ω)} at hh
  filter_upwards [hh] with N hN
  change ¬ planarShiftedNormUpperThreshold (Nat.succPNat N.natPred) v u ≤
    planarShiftedCharpolyNormSq (Nat.succPNat N.natPred) v c u
      (A (Nat.succPNat N.natPred) ω) at hN
  rw [PNat.succPNat_natPred] at hN
  exact lt_of_not_ge hN

/-- Almost-sure logarithmic upper rate in Proposition 4.3, with no independence across sizes. -/
theorem ae_planarShiftedNorm_log_upper
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c (A N))
    (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1) (u : ℂ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : Size in atTop,
      Real.log (planarShiftedCharpolyNormSq N v c u (A N ω)) / (N : ℝ) ≤
        -1 + (1-v) * ‖u‖ ^ 2 + ε := by
  filter_upwards [ae_eventually_planarShiftedNorm_lt_threshold P A c hA v hc hv u] with ω hω
  intro ε hε
  have heps := (tendsto_log_planarShiftedNormUpperThreshold v hv u).eventually
    (gt_mem_nhds (lt_add_of_pos_right (-1 + (1-v) * ‖u‖ ^ 2) hε))
  filter_upwards [hω, heps] with N hN hlim
  have hpos : 0 < planarShiftedCharpolyNormSq N v c u (A N ω) :=
    planarShiftedPolynomialNormSq_pos N v c (((1-v : ℝ) : ℂ) * u) hc (Matrix.charpoly_monic _)
  have hsize : 0 < (N : ℝ) := by exact_mod_cast N.pos
  exact (div_le_div_of_nonneg_right (Real.log_le_log hpos hN.le) hsize.le).trans hlim.le

/-- A simultaneous countable family of shifts has one common event of full measure. -/
theorem ae_forall_planarShiftedNorm_log_upper {ι : Type*} [Countable ι]
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c (A N))
    (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1) (u : ι → ℂ) :
    ∀ᵐ ω ∂P, ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : Size in atTop,
      Real.log (planarShiftedCharpolyNormSq N v c (u i) (A N ω)) / (N : ℝ) ≤
        -1 + (1-v) * ‖u i‖ ^ 2 + ε :=
  ae_all_iff.mpr (fun i => ae_planarShiftedNorm_log_upper P A c hA v hc hv (u i))

/-- The same upper rate as a literal extended-real limsup, without any artificial
bounded-below premise on the logarithmic sequence. -/
theorem ae_planarShiftedNorm_limsup_le
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c (A N))
    (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1) (u : ℂ) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun N : Size =>
        (Real.log (planarShiftedCharpolyNormSq N v c u (A N ω)) / (N : ℝ) : EReal)) atTop ≤
          ((-1 + (1-v) * ‖u‖ ^ 2 : ℝ) : EReal) := by
  filter_upwards [ae_planarShiftedNorm_log_upper P A c hA v hc hv u] with ω hω
  apply EReal.le_of_forall_lt_iff_le.mp
  intro b hb
  have hb' : -1 + (1-v) * ‖u‖ ^ 2 < b := EReal.coe_lt_coe_iff.mp hb
  apply Filter.limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hω (b - (-1 + (1-v) * ‖u‖ ^ 2)) (sub_pos.mpr hb')] with N hN
  exact EReal.coe_le_coe (hN.trans_eq (by ring))

/-- Literal limsup control on one full-measure event for a countable family of shifts. -/
theorem ae_forall_planarShiftedNorm_limsup_le {ι : Type*} [Countable ι]
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c (A N))
    (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1) (u : ι → ℂ) :
    ∀ᵐ ω ∂P, ∀ i,
      Filter.limsup (fun N : Size =>
        (Real.log (planarShiftedCharpolyNormSq N v c (u i) (A N ω)) / (N : ℝ) : EReal)) atTop ≤
          ((-1 + (1-v) * ‖u i‖ ^ 2 : ℝ) : EReal) :=
  ae_all_iff.mpr (fun i => ae_planarShiftedNorm_limsup_le P A c hA v hc hv (u i))

end HeatFlow
