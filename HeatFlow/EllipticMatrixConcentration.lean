module

public import HeatFlow.EllipticEnsembleConcentration
public import HeatFlow.EllipticMeanSpectrumMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace HeatFlow

/-- The exact finite center agrees with the actual normalized expected spectral measure. -/
theorem integral_ellipticMeanSpectrumMeasure_eq_center (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (f : ℂ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ u, ‖f u‖ ≤ M) :
    (∫ u, f u ∂ellipticMeanSpectrumMeasure N c) =
      (N : ℝ)⁻¹ * ellipticHermiteLinearCenter N c f :=
  integral_ellipticMeanSpectrumMeasure_eq_sum_heatHermite N c hc f hf M hM

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Actual empirical spectral tests are measurable up to completion. -/
theorem EllipticGaussian.aemeasurable_eigenvalueMeasure_test {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1) (f : ℂ → ℝ) (hf : Measurable f) :
    AEMeasurable (fun ω => ∫ u, f u ∂eigenvalueMeasure N (A ω)) P := by
  obtain ⟨e, he, hr, hl⟩ := hA.exists_orderedEigenvalueLaw hc
  have hm : Measurable (fun ω => (N : ℝ)⁻¹ * ∑ i : Fin (N : ℕ), f (e ω i)) :=
    measurable_const.mul (Finset.measurable_sum _ (fun i _ => hf.comp ((measurable_pi_apply i).comp he)))
  apply hm.aemeasurable.congr
  filter_upwards [hr] with ω hω
  exact (integral_eigenvalueMeasure_of_root_tuple N (A ω) (e ω) hω.2 f).symm

/-- The scalar distribution of every measurable empirical test is exactly its finite ensemble law. -/
theorem EllipticGaussian.map_eigenvalueMeasure_test {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1) (f : ℂ → ℝ) (hf : Measurable f) :
    P.map (fun ω => ∫ u, f u ∂eigenvalueMeasure N (A ω)) =
      (ellipticPolynomialEnsemble N c).map
        (fun y : Fin (N : ℕ) → ℂ => (N : ℝ)⁻¹ * ∑ i, f (y i)) := by
  let _ : IsProbabilityMeasure (P.map A) :=
    hA.map_eq_finiteEllipticGaussianLaw.symm ▸ finiteEllipticGaussianLaw_probability N 1 c
  let _ : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map hA.measurable.aemeasurable
  obtain ⟨e, he, hr, hl⟩ := hA.exists_orderedEigenvalueLaw hc
  let S := Equiv.Perm (Fin (N : ℕ))
  let μ := (uniformSchurPermutationMeasure (N : ℕ)).prod P
  let sample (p : S × Ω) := e p.2 ∘ p.1.symm
  let avg (y : Fin (N : ℕ) → ℂ) := (N : ℝ)⁻¹ * ∑ i, f (y i)
  have hm : Measurable avg := measurable_const.mul
    (Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i)))
  have hsample : Measurable sample := (measurable_schurUniformPermutationSample _).comp
    (measurable_fst.prodMk (he.comp measurable_snd))
  have hmap : μ.map sample = ellipticPolynomialEnsemble N c :=
    map_uniformSchurPermutation_orderedTuple P N c e he hl
  have hsnd : MeasurePreserving (Prod.snd : S × Ω → Ω) μ P :=
    measurePreserving_snd (μ := uniformSchurPermutationMeasure (N : ℕ)) (ν := P)
  have hperm : avg ∘ sample = (avg ∘ e) ∘ (Prod.snd : S × Ω → Ω) := by
    funext p
    change (N : ℝ)⁻¹ * (∑ i : Fin (N : ℕ), f (e p.2 (p.1.symm i))) =
      (N : ℝ)⁻¹ * (∑ i : Fin (N : ℕ), f (e p.2 i))
    rw [Equiv.sum_comp p.1.symm (fun i => f (e p.2 i))]
  have hroot : (avg ∘ e) =ᵐ[P] (fun ω => ∫ u, f u ∂eigenvalueMeasure N (A ω)) := by
    filter_upwards [hr] with ω hω
    exact (integral_eigenvalueMeasure_of_root_tuple N (A ω) (e ω) hω.2 f).symm
  calc
    _ = P.map (avg ∘ e) := (Measure.map_congr hroot).symm
    _ = μ.map ((avg ∘ e) ∘ Prod.snd) := by
      rw [← Measure.map_map (hm.comp he) measurable_snd, hsnd.map_eq]
    _ = μ.map (avg ∘ sample) := by rw [hperm]
    _ = _ := by rw [← Measure.map_map hm hsample, hmap]

/-- Exact tail-event transport from an arbitrary actual matrix law to its finite ensemble. -/
theorem EllipticGaussian.test_abs_tail_eq_ensemble {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1) (f : ℂ → ℝ) (hf : Measurable f) (a ε : ℝ) :
    P.real {ω | ε ≤ |(∫ u, f u ∂eigenvalueMeasure N (A ω)) - a|} =
      (ellipticPolynomialEnsemble N c).real
        {y | ε ≤ |(N : ℝ)⁻¹ * (∑ i : Fin (N : ℕ), f (y i)) - a|} := by
  let T : Set ℝ := {r | ε ≤ |r - a|}
  have hT : MeasurableSet T := by
    apply measurableSet_le measurable_const
    exact (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  have hm : Measurable (fun y : Fin (N : ℕ) → ℂ => (N : ℝ)⁻¹ * ∑ i, f (y i)) :=
    measurable_const.mul (Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i)))
  have he : P {ω | ε ≤ |(∫ u, f u ∂eigenvalueMeasure N (A ω)) - a|} =
      ellipticPolynomialEnsemble N c {y | ε ≤ |(N : ℝ)⁻¹ * (∑ i : Fin (N : ℕ), f (y i)) - a|} := by
    calc
      _ = (P.map (fun ω => ∫ u, f u ∂eigenvalueMeasure N (A ω))) T :=
        (Measure.map_apply_of_aemeasurable (hA.aemeasurable_eigenvalueMeasure_test hc f hf) hT).symm
      _ = _ := by rw [hA.map_eigenvalueMeasure_test hc f hf, Measure.map_apply hm hT]; rfl
  exact congrArg ENNReal.toReal he

/-- Uniform finite tail bound for actual matrices, centered at their actual expected spectral law. -/
theorem ellipticGaussian_test_abs_tail_exists_rate (f : ℂ → ℝ) (hf : Measurable f)
    (M : ℝ) (hM0 : 0 < M) (hM : ∀ u, ‖f u‖ ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (N : Size) (c : ℂ) (A : Ω → Mat N),
      EllipticGaussian P N 1 c A → ‖c‖ < 1 →
      P.real {ω | ε ≤ |(∫ u, f u ∂eigenvalueMeasure N (A ω)) -
        (∫ u, f u ∂ellipticMeanSpectrumMeasure N c)|} ≤ 2 * Real.exp (-b * (N : ℕ)) := by
  obtain ⟨b, hb, htail⟩ := ellipticEnsemble_abs_tail_exists_rate f hf M hM0 hM ε hε
  refine ⟨b, hb, ?_⟩
  intro N c A hA hc
  rw [hA.test_abs_tail_eq_ensemble hc f hf,
    integral_ellipticMeanSpectrumMeasure_eq_center N c hc f hf M hM]
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.pos
  have hs : {y : Fin (N : ℕ) → ℂ | ε ≤
      |(N : ℝ)⁻¹ * (∑ i, f (y i)) - (N : ℝ)⁻¹ * ellipticHermiteLinearCenter N c f|} =
      {y | (N : ℕ) * ε ≤ |(∑ i, f (y i)) - ellipticHermiteLinearCenter N c f|} := by
    ext y
    have he : |(N : ℝ)⁻¹ * (∑ i, f (y i)) - (N : ℝ)⁻¹ * ellipticHermiteLinearCenter N c f| =
        |(∑ i, f (y i)) - ellipticHermiteLinearCenter N c f| / (N : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN)]
      ring
    simp only [Set.mem_ofPred_eq, he, le_div_iff₀ hN]
    ring_nf
  rw [hs]
  exact htail N c hc

/-- First Borel-Cantelli for exponentially small finite-size tails; no cross-size independence is assumed. -/
theorem ae_tendsto_zero_of_size_exponential_tails [IsFiniteMeasure P]
    (D : Size → Ω → ℝ)
    (hD : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ N : Size,
      P.real {ω | ε ≤ |D N ω|} ≤ 2 * Real.exp (-b * (N : ℕ))) :
    ∀ᵐ ω ∂P, Tendsto (fun N : Size => D N ω) atTop (𝓝 0) := by
  have hevent (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂P, ∀ᶠ N : Size in atTop, |D N ω| < ε := by
    obtain ⟨b, hb, htail⟩ := hD ε hε
    have hsum : Summable (fun N : Size => 2 * Real.exp (-b * (N : ℕ))) := by
      have hs := (Real.summable_exp_nat_mul_iff.mpr (show -b < 0 by linarith)).mul_left 2
      have hs' : Summable (fun N : Size => 2 * Real.exp ((N : ℝ) * (-b))) := by
        simpa only [Function.comp_def] using hs.comp_injective PNat.coe_injective
      exact hs'.congr (fun N => by rw [mul_comm (N : ℝ) (-b)])
    have hp (N : Size) : P {ω | ε ≤ |D N ω|} ≤ ENNReal.ofReal (2 * Real.exp (-b * (N : ℕ))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (htail N)
    have hfinite : (∑' N : Size, P {ω | ε ≤ |D N ω|}) ≠ ∞ :=
      (lt_of_le_of_lt (tsum_le_tsum hp) hsum.tsum_ofReal_lt_top).ne
    filter_upwards [ae_finite_setOfPred_mem hfinite] with ω hω
    have hco : ∀ᶠ N : Size in cofinite, ¬(ε ≤ |D N ω|) := hω.eventually_cofinite_notMem
    have : NoTopOrder Size := ⟨fun N => ⟨⟨(N : ℕ) + 1, by omega⟩, by
      change ¬((N : ℕ) + 1 ≤ (N : ℕ))
      omega⟩⟩
    exact (hco.filter_mono atTop_le_cofinite).mono (fun N hN => lt_of_not_ge hN)
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᶠ N : Size in atTop,
      |D N ω| < 1 / (n + 1 : ℝ) := by
    apply ae_all_iff.mpr
    intro n
    exact hevent (1 / (n + 1 : ℝ)) (by positivity)
  filter_upwards [hall] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (hω n).mono (fun N hN => by simpa only [Real.dist_eq, sub_zero] using hN.trans hn)

/-- Actual finite spectral tests concentrate almost surely around their own expected mean law. -/
theorem EllipticGaussian.ae_tendsto_test_sub_mean (X : RandomMatrixSequence Ω) (c : Size → ℂ)
    (hX : ∀ N : Size, EllipticGaussian P N 1 (c N) (X N)) (hc : ∀ N, ‖c N‖ < 1)
    (f : ℂ → ℝ) (hf : Measurable f) (M : ℝ) (hM0 : 0 < M) (hM : ∀ u, ‖f u‖ ≤ M) :
    ∀ᵐ ω ∂P, Tendsto (fun N : Size =>
      (∫ u, f u ∂eigenvalueMeasure N (X N ω)) -
        (∫ u, f u ∂ellipticMeanSpectrumMeasure N (c N))) atTop (𝓝 0) := by
  let N₁ : Size := ⟨1, by decide⟩
  let _ : IsProbabilityMeasure (P.map (X N₁)) :=
    (hX N₁).map_eq_finiteEllipticGaussianLaw.symm ▸ finiteEllipticGaussianLaw_probability N₁ 1 (c N₁)
  let _ : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map (hX N₁).measurable.aemeasurable
  apply ae_tendsto_zero_of_size_exponential_tails
  intro ε hε
  obtain ⟨b, hb, htail⟩ := ellipticGaussian_test_abs_tail_exists_rate (P := P) f hf M hM0 hM ε hε
  exact ⟨b, hb, fun N => htail N (c N) (X N) (hX N) (hc N)⟩

/-- Bounded-continuous test form of the almost-sure concentration conclusion. -/
theorem EllipticGaussian.ae_tendsto_boundedContinuous_test_sub_mean
    (X : RandomMatrixSequence Ω) (c : Size → ℂ)
    (hX : ∀ N : Size, EllipticGaussian P N 1 (c N) (X N)) (hc : ∀ N, ‖c N‖ < 1)
    (f : BoundedContinuousFunction ℂ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : Size =>
      (∫ u, f u ∂eigenvalueMeasure N (X N ω)) -
        (∫ u, f u ∂ellipticMeanSpectrumMeasure N (c N))) atTop (𝓝 0) := by
  exact EllipticGaussian.ae_tendsto_test_sub_mean X c hX hc f f.continuous.measurable
    (‖f‖ + 1) (by positivity) (fun u => (f.norm_coe_le_norm u).trans (by linarith))

end HeatFlow
