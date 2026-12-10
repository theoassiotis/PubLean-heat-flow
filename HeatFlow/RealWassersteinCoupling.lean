module

public import HeatFlow.WeakMomentConvergence
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Order.Monotone
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Real quantile couplings and literal transport costs. These constructions
use the actual marginal probability measures, without postulating a coupling. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace HeatFlow

/-- Generalized inverse of the actual real probability CDF. Only levels in
(0,1) carry mass in the common-uniform construction. -/
def realQuantile (μ : Measure ℝ) (u : ℝ) : ℝ := sInf {x : ℝ | u ≤ cdf μ x}

private theorem quantile_level_nonempty (μ : Measure ℝ) (u : ℝ) (hu : u < 1) :
    {x : ℝ | u ≤ cdf μ x}.Nonempty := by
  obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu)).exists
  exact ⟨x, hx.le⟩

private theorem quantile_level_bddBelow (μ : Measure ℝ) (u : ℝ) (hu : 0 < u) :
    BddBelow {x : ℝ | u ≤ cdf μ x} := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu)).exists
  refine ⟨a, fun x hx => ?_⟩
  by_contra hn
  have hh := monotone_cdf μ (le_of_lt (lt_of_not_ge hn))
  exact (not_lt_of_ge (hx.trans hh)) ha

/-- Right continuity makes the generalized inverse attain its defining level. -/
theorem le_cdf_realQuantile (μ : Measure ℝ) (u : ℝ) (hu : 0 < u) (hu₁ : u < 1) :
    u ≤ cdf μ (realQuantile μ u) := by
  let A := {x : ℝ | u ≤ cdf μ x}
  have hA : A.Nonempty := quantile_level_nonempty μ u hu₁
  have hB : BddBelow A := quantile_level_bddBelow μ u hu
  have hsubset : A ⊆ Ici (sInf A) := fun x hx => csInf_le hB hx
  have hcont : ContinuousWithinAt (cdf μ) A (sInf A) :=
    ((cdf μ).right_continuous (sInf A)).mono hsubset
  have he := MonotoneOn.map_csInf_of_continuousWithinAt hcont ((monotone_cdf μ).monotoneOn A) hA hB
  have hh : u ≤ sInf (cdf μ '' A) := le_csInf (hA.image _) (by
    rintro y ⟨x, hx, rfl⟩
    exact hx)
  rw [← he] at hh
  exact hh

/-- The exact inverse-CDF equivalence on the open unit interval. -/
theorem realQuantile_le_iff (μ : Measure ℝ) (u x : ℝ) (hu : 0 < u) (hu₁ : u < 1) :
    realQuantile μ u ≤ x ↔ u ≤ cdf μ x := by
  constructor
  · intro hx
    exact (le_cdf_realQuantile μ u hu hu₁).trans (monotone_cdf μ hx)
  · intro hx
    exact csInf_le (quantile_level_bddBelow μ u hu) hx

/-- Quantiles are monotone on the interval supporting the common uniform law. -/
theorem monotoneOn_realQuantile (μ : Measure ℝ) : MonotoneOn (realQuantile μ) (Ioo 0 1) := by
  intro u hu v hv huv
  exact (realQuantile_le_iff μ u (realQuantile μ v) hu.1 hu.2).mpr
    (huv.trans (le_cdf_realQuantile μ v hv.1 hv.2))

/-- The fixed probability space for all quantile couplings. -/
def realCouplingUniform : Measure ℝ := volume.restrict (Ioo 0 1)

instance isProbabilityMeasure_realCouplingUniform : IsProbabilityMeasure realCouplingUniform := by
  constructor
  simp [realCouplingUniform, Real.volume_Ioo]

instance nullSingletonClass_realCouplingUniform : NullSingletonClass realCouplingUniform := by
  dsimp [realCouplingUniform]
  infer_instance

theorem aemeasurable_realQuantile (μ : Measure ℝ) :
    AEMeasurable (realQuantile μ) realCouplingUniform :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (monotoneOn_realQuantile μ)

/-- A uniform variable passed through the actual quantile has the prescribed law. -/
theorem map_realQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    realCouplingUniform.map (realQuantile μ) = μ := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_realQuantile μ) measurableSet_Iic]
  have he : (realQuantile μ ⁻¹' Iic x) =ᵐ[realCouplingUniform] Iic (cdf μ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact realQuantile_le_iff μ u x hu.1 hu.2
  rw [measure_congr he]
  rw [realCouplingUniform, restrict_Ioo_eq_restrict_Ioc, Measure.restrict_apply measurableSet_Iic,
    Iic_inter_Ioc_of_le (cdf_le_one μ x), Real.volume_Ioc,
    sub_zero]
  exact ofReal_cdf μ x

/-- A literal real coupling is a probability on the product with both specified marginals. -/
structure IsRealCoupling (π : ProbabilityMeasure (ℝ × ℝ)) (μ ν : ProbabilityMeasure ℝ) : Prop where
  fst_map : (π : Measure (ℝ × ℝ)).map Prod.fst = (μ : Measure ℝ)
  snd_map : (π : Measure (ℝ × ℝ)).map Prod.snd = (ν : Measure ℝ)

/-- The joint law of the two quantiles of one common uniform variable. -/
def realQuantileCoupling (μ ν : ProbabilityMeasure ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨realCouplingUniform.map (fun u => (realQuantile μ u, realQuantile ν u)),
    inferInstance⟩

/-- The common-uniform quantile law has exactly the requested two marginals. -/
theorem isRealCoupling_realQuantileCoupling (μ ν : ProbabilityMeasure ℝ) :
    IsRealCoupling (realQuantileCoupling μ ν) μ ν := by
  constructor
  · change (realCouplingUniform.map (fun u => (realQuantile μ u, realQuantile ν u))).map Prod.fst = _
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      ((aemeasurable_realQuantile μ).prodMk (aemeasurable_realQuantile ν))]
    exact map_realQuantile μ
  · change (realCouplingUniform.map (fun u => (realQuantile μ u, realQuantile ν u))).map Prod.snd = _
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      ((aemeasurable_realQuantile μ).prodMk (aemeasurable_realQuantile ν))]
    exact map_realQuantile ν

/-- Weak convergence to a nonatomic real law implies pointwise CDF convergence. -/
theorem Weakly.tendsto_cdf_of_nullSingleton
    {ι : Type*} {l : Filter ι} (μn : ι → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    [NullSingletonClass (μ : Measure ℝ)]
    (hw : Weakly l (fun n => (μn n : Measure ℝ)) μ) (x : ℝ) :
    Tendsto (fun n => cdf (μn n) x) l (𝓝 (cdf μ x)) := by
  have ht := (weakly_iff_tendsto_probabilityMeasure l μn μ).mp hw
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht
    (E := Iic x) (by simp)
  have hr := (ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure ℝ) (Iic x))).tendsto.comp hh
  dsimp only [Function.comp_def] at hr
  simpa only [cdf_eq_real, measureReal_def] using hr

/-- Rational CDF convergence gives almost-everywhere convergence of common-uniform
quantiles. Excluding the countable rational CDF range handles all flat CDF intervals. -/
theorem ae_tendsto_realQuantile_of_tendsto_cdf_rat
    {ι : Type*} {l : Filter ι} (μn : ι → Measure ℝ) (μ : Measure ℝ)
    (hcdf : ∀ q : ℚ, Tendsto (fun n => cdf (μn n) (q : ℝ)) l (𝓝 (cdf μ (q : ℝ)))) :
    ∀ᵐ u ∂realCouplingUniform, Tendsto (fun n => realQuantile (μn n) u) l (𝓝 (realQuantile μ u)) := by
  have hnull : realCouplingUniform (range (fun q : ℚ => cdf μ (q : ℝ))) = 0 :=
    (Set.countable_range _).measure_zero _
  have hav : ∀ᵐ u ∂realCouplingUniform, u ∉ range (fun q : ℚ => cdf μ (q : ℝ)) := by
    exact (compl_mem_ae_iff.mpr hnull)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hav] with u hu hav
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q, haq, hq⟩ := exists_rat_btwn ha
    have hlow : cdf μ (q : ℝ) < u := by
      apply lt_of_not_ge
      intro hh
      exact (not_le_of_gt hq) ((realQuantile_le_iff μ u q hu.1 hu.2).mpr hh)
    filter_upwards [(hcdf q).eventually (Iio_mem_nhds hlow)] with n hn
    have hh : (q : ℝ) < realQuantile (μn n) u := by
      apply lt_of_not_ge
      intro hqle
      exact (not_le_of_gt hn) ((realQuantile_le_iff (μn n) u q hu.1 hu.2).mp hqle)
    exact haq.trans hh
  · intro b hb
    obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hb
    have hhigh : u < cdf μ (q : ℝ) := by
      have hh : u ≤ cdf μ (q : ℝ) :=
        (realQuantile_le_iff μ u q hu.1 hu.2).mp hq.le
      have hn : u ≠ cdf μ (q : ℝ) := fun he => hav ⟨q, he.symm⟩
      exact lt_of_le_of_ne hh hn
    filter_upwards [(hcdf q).eventually (Ioi_mem_nhds hhigh)] with n hn
    exact ((realQuantile_le_iff (μn n) u q hu.1 hu.2).mpr hn.le).trans_lt hqb

/-- Common-uniform quantiles converge almost everywhere under weak convergence
to a nonatomic target. -/
theorem Weakly.ae_tendsto_realQuantile
    {ι : Type*} {l : Filter ι} (μn : ι → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    [NullSingletonClass (μ : Measure ℝ)]
    (hw : Weakly l (fun n => (μn n : Measure ℝ)) μ) :
    ∀ᵐ u ∂realCouplingUniform, Tendsto (fun n => realQuantile (μn n) u) l (𝓝 (realQuantile μ u)) :=
  ae_tendsto_realQuantile_of_tendsto_cdf_rat (fun n => (μn n : Measure ℝ)) μ
    (fun q => hw.tendsto_cdf_of_nullSingleton μn μ q)

/-- The actual first absolute transport cost of a product probability. -/
def realCouplingCost (π : ProbabilityMeasure (ℝ × ℝ)) : ℝ :=
  ∫ p, |p.1 - p.2| ∂(π : Measure (ℝ × ℝ))

/-- The literal infimum of transport costs over all probability couplings.
The results below verify genuine cost integrability under finite first moments. -/
def realWassersteinOne (μ ν : ProbabilityMeasure ℝ) : ℝ :=
  sInf {d : ℝ | ∃ π : ProbabilityMeasure (ℝ × ℝ), IsRealCoupling π μ ν ∧ d = realCouplingCost π}

theorem IsRealCoupling.integrable_fst {π : ProbabilityMeasure (ℝ × ℝ)}
    {μ ν : ProbabilityMeasure ℝ} (hπ : IsRealCoupling π μ ν) (f : ℝ → ℝ)
    (hf : Integrable f (μ : Measure ℝ)) : Integrable (fun p => f p.1) (π : Measure (ℝ × ℝ)) := by
  have hfm : Integrable f ((π : Measure (ℝ × ℝ)).map Prod.fst) := hπ.fst_map.symm ▸ hf
  exact (integrable_map_measure hfm.aestronglyMeasurable measurable_fst.aemeasurable).mp hfm

theorem IsRealCoupling.integrable_snd {π : ProbabilityMeasure (ℝ × ℝ)}
    {μ ν : ProbabilityMeasure ℝ} (hπ : IsRealCoupling π μ ν) (f : ℝ → ℝ)
    (hf : Integrable f (ν : Measure ℝ)) : Integrable (fun p => f p.2) (π : Measure (ℝ × ℝ)) := by
  have hfm : Integrable f ((π : Measure (ℝ × ℝ)).map Prod.snd) := hπ.snd_map.symm ▸ hf
  exact (integrable_map_measure hfm.aestronglyMeasurable measurable_snd.aemeasurable).mp hfm

theorem IsRealCoupling.integral_fst {π : ProbabilityMeasure (ℝ × ℝ)}
    {μ ν : ProbabilityMeasure ℝ} (hπ : IsRealCoupling π μ ν) (f : ℝ → ℝ)
    (hf : Integrable f (μ : Measure ℝ)) :
    (∫ p, f p.1 ∂(π : Measure (ℝ × ℝ))) = ∫ x, f x ∂(μ : Measure ℝ) := by
  have hfm : Integrable f ((π : Measure (ℝ × ℝ)).map Prod.fst) := hπ.fst_map.symm ▸ hf
  rw [← integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable, hπ.fst_map]

theorem IsRealCoupling.integral_snd {π : ProbabilityMeasure (ℝ × ℝ)}
    {μ ν : ProbabilityMeasure ℝ} (hπ : IsRealCoupling π μ ν) (f : ℝ → ℝ)
    (hf : Integrable f (ν : Measure ℝ)) :
    (∫ p, f p.2 ∂(π : Measure (ℝ × ℝ))) = ∫ x, f x ∂(ν : Measure ℝ) := by
  have hfm : Integrable f ((π : Measure (ℝ × ℝ)).map Prod.snd) := hπ.snd_map.symm ▸ hf
  rw [← integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable, hπ.snd_map]

/-- Every coupling has a genuinely integrable cost when its two marginal first moments are finite. -/
theorem IsRealCoupling.integrable_cost {π : ProbabilityMeasure (ℝ × ℝ)}
    {μ ν : ProbabilityMeasure ℝ} (hπ : IsRealCoupling π μ ν)
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) (π : Measure (ℝ × ℝ)) :=
  ((hπ.integrable_fst _ hμ).sub (hπ.integrable_snd _ hν)).abs

private theorem realTransportCosts_nonempty (μ ν : ProbabilityMeasure ℝ) :
    {d : ℝ | ∃ π : ProbabilityMeasure (ℝ × ℝ), IsRealCoupling π μ ν ∧ d = realCouplingCost π}.Nonempty :=
  ⟨_, realQuantileCoupling μ ν, isRealCoupling_realQuantileCoupling μ ν, rfl⟩

private theorem realTransportCosts_bddBelow (μ ν : ProbabilityMeasure ℝ) :
    BddBelow {d : ℝ | ∃ π : ProbabilityMeasure (ℝ × ℝ), IsRealCoupling π μ ν ∧ d = realCouplingCost π} := by
  refine ⟨0, ?_⟩
  rintro d ⟨π, _, rfl⟩
  exact integral_nonneg (fun _ => abs_nonneg _)

theorem realWassersteinOne_nonneg (μ ν : ProbabilityMeasure ℝ) : 0 ≤ realWassersteinOne μ ν := by
  apply le_csInf (realTransportCosts_nonempty μ ν)
  rintro d ⟨π, _, rfl⟩
  exact integral_nonneg (fun _ => abs_nonneg _)

theorem realWassersteinOne_le_cost {π : ProbabilityMeasure (ℝ × ℝ)}
    {μ ν : ProbabilityMeasure ℝ} (hπ : IsRealCoupling π μ ν) :
    realWassersteinOne μ ν ≤ realCouplingCost π :=
  csInf_le (realTransportCosts_bddBelow μ ν) ⟨π, hπ, rfl⟩

/-- The elementary transport inequality for each actual coupling. -/
theorem IsRealCoupling.lipschitz_integral_sub_le_cost {π : ProbabilityMeasure (ℝ × ℝ)}
    {μ ν : ProbabilityMeasure ℝ} (hπ : IsRealCoupling π μ ν)
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (L : ℝ≥0) (f : ℝ → ℝ) (hf : LipschitzWith L f)
    (hfμ : Integrable f (μ : Measure ℝ)) (hfν : Integrable f (ν : Measure ℝ)) :
    |(∫ x, f x ∂(ν : Measure ℝ)) - ∫ x, f x ∂(μ : Measure ℝ)| ≤ (L : ℝ) * realCouplingCost π := by
  rw [← hπ.integral_fst f hfμ, ← hπ.integral_snd f hfν,
    ← integral_sub (hπ.integrable_snd f hfν) (hπ.integrable_fst f hfμ)]
  calc
    _ ≤ ∫ p, |f p.2 - f p.1| ∂(π : Measure (ℝ × ℝ)) := abs_integral_le_integral_abs
    _ ≤ ∫ p, (L : ℝ) * |p.1 - p.2| ∂(π : Measure (ℝ × ℝ)) := by
      apply integral_mono ((hπ.integrable_snd f hfν).sub (hπ.integrable_fst f hfμ)).abs
        ((hπ.integrable_cost hμ hν).const_mul _)
      intro p
      simpa only [Pi.sub_apply, Real.dist_eq, abs_sub_comm] using hf.dist_le_mul p.2 p.1
    _ = _ := integral_const_mul _ _

/-- The one-sided Kantorovich--Rubinstein inequality for the literal infimum
of coupling costs. Both marginal first moments are actual integrable functions. -/
theorem lipschitzIntegralTransportBound_realWassersteinOne
    (μ ν : ProbabilityMeasure ℝ)
    (hμ : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (hν : Integrable (fun x : ℝ => x) (ν : Measure ℝ)) :
    LipschitzIntegralTransportBound μ ν (realWassersteinOne μ ν) := by
  refine ⟨realWassersteinOne_nonneg μ ν, ?_⟩
  intro L f hf hfμ hfν
  by_cases hL : L = 0
  · have hh := (isRealCoupling_realQuantileCoupling μ ν).lipschitz_integral_sub_le_cost
      hμ hν L f hf hfμ hfν
    simpa only [hL, NNReal.coe_zero, zero_mul] using hh
  · have hLp : 0 < (L : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hL
    have hb : |(∫ x, f x ∂(ν : Measure ℝ)) - ∫ x, f x ∂(μ : Measure ℝ)| / (L : ℝ) ≤
        realWassersteinOne μ ν := by
      apply le_csInf (realTransportCosts_nonempty μ ν)
      rintro d ⟨π, hπ, rfl⟩
      apply (div_le_iff₀ hLp).mpr
      simpa only [mul_comm] using hπ.lipschitz_integral_sub_le_cost hμ hν L f hf hfμ hfν
    exact (div_le_iff₀ hLp).mp hb |>.trans_eq (mul_comm _ _)

/-- Integrability under a marginal is exactly integrability of its quantile on
the common probability space. -/
theorem integrable_comp_realQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : AEStronglyMeasurable f μ) :
    Integrable (fun u => f (realQuantile μ u)) realCouplingUniform ↔ Integrable f μ := by
  have hf' : AEStronglyMeasurable f (realCouplingUniform.map (realQuantile μ)) :=
    (map_realQuantile μ).symm ▸ hf
  have hh := integrable_map_measure hf' (aemeasurable_realQuantile μ)
  rw [map_realQuantile μ] at hh
  exact hh.symm

theorem integral_comp_realQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : AEStronglyMeasurable f μ) :
    (∫ u, f (realQuantile μ u) ∂realCouplingUniform) = ∫ x, f x ∂μ := by
  have hf' : AEStronglyMeasurable f (realCouplingUniform.map (realQuantile μ)) :=
    (map_realQuantile μ).symm ▸ hf
  rw [← integral_map (aemeasurable_realQuantile μ) hf', map_realQuantile μ]

/-- The actual cost of the constructed coupling is its common-uniform L¹ error. -/
theorem realCouplingCost_realQuantileCoupling (μ ν : ProbabilityMeasure ℝ) :
    realCouplingCost (realQuantileCoupling μ ν) =
      ∫ u, |realQuantile μ u - realQuantile ν u| ∂realCouplingUniform := by
  exact integral_map ((aemeasurable_realQuantile μ).prodMk (aemeasurable_realQuantile ν))
    (by fun_prop)

/-- A real-valued Scheffé argument: a.e. convergence and convergence of absolute
first moments imply L¹ convergence. The dominated expression is
|f_n|+|f|-|f_n-f|, bounded by 2|f|. -/
theorem tendsto_integral_abs_sub_of_ae_of_integral_abs
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {l : Filter ι} [l.IsCountablyGenerated]
    (f : ι → Ω → ℝ) (g : Ω → ℝ) (hf : ∀ n, Integrable (f n) P) (hg : Integrable g P)
    (hae : ∀ᵐ x ∂P, Tendsto (fun n => f n x) l (𝓝 (g x)))
    (habs : Tendsto (fun n => ∫ x, |f n x| ∂P) l (𝓝 (∫ x, |g x| ∂P))) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂P) l (𝓝 0) := by
  let H : ι → Ω → ℝ := fun n x => |f n x| + |g x| - |f n x - g x|
  have hH (n : ι) : Integrable (H n) P := ((hf n).abs.add hg.abs).sub ((hf n).sub hg).abs
  have hb (n : ι) (x : Ω) : ‖H n x‖ ≤ 2 * |g x| := by
    have hlo : 0 ≤ H n x := by dsimp [H]; linarith [abs_sub (f n x) (g x)]
    rw [Real.norm_eq_abs, abs_of_nonneg hlo]
    have hh' : |f n x| ≤ |f n x - g x| + |g x| := by
      simpa only [sub_add_cancel] using abs_add_le (f n x - g x) (g x)
    dsimp [H]
    linarith
  have hlim : ∀ᵐ x ∂P, Tendsto (fun n => H n x) l (𝓝 (2 * |g x|)) := by
    filter_upwards [hae] with x hx
    have hh := (hx.abs.add_const |g x|).sub (hx.sub_const (g x)).abs
    dsimp only [H]
    simpa only [sub_self, abs_zero, sub_zero, two_mul] using hh
  have hD := tendsto_integral_filter_of_dominated_convergence (μ := P)
    (fun x => 2 * |g x|) (Eventually.of_forall (fun n => (hH n).aestronglyMeasurable))
    (Eventually.of_forall (fun n => ae_of_all P (hb n))) (hg.abs.const_mul 2) hlim
  have he (n : ι) : (∫ x, |f n x - g x| ∂P) =
      (∫ x, |f n x| ∂P) + (∫ x, |g x| ∂P) - ∫ x, H n x ∂P := by
    rw [show (∫ x, H n x ∂P) = (∫ x, |f n x| ∂P) + (∫ x, |g x| ∂P) -
        ∫ x, |f n x - g x| ∂P by
      change (∫ x, (|f n x| + |g x|) - |f n x - g x| ∂P) = _
      rw [integral_sub (f := fun x => |f n x| + |g x|) (g := fun x => |f n x - g x|)
        ((hf n).abs.add hg.abs) ((hf n).sub hg).abs,
        integral_add (f := fun x => |f n x|) (g := fun x => |g x|) (hf n).abs hg.abs]]
    ring
  simp_rw [he]
  have hh := (habs.add_const (∫ x, |g x| ∂P)).sub hD
  rw [integral_const_mul] at hh
  simpa only [← two_mul, sub_self] using hh

/-- Weak convergence and convergence of absolute first moments give vanishing
cost for the explicitly constructed quantile couplings to a nonatomic target. -/
theorem Weakly.tendsto_realQuantileCoupling_cost
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μn : ι → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    [NullSingletonClass (μ : Measure ℝ)]
    (hw : Weakly l (fun n => (μn n : Measure ℝ)) μ)
    (hfirstn : ∀ n, Integrable (fun x : ℝ => x) (μn n : Measure ℝ))
    (hfirst : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (habs : Tendsto (fun n => ∫ x, |x| ∂(μn n : Measure ℝ)) l (𝓝 (∫ x, |x| ∂(μ : Measure ℝ)))) :
    Tendsto (fun n => realCouplingCost (realQuantileCoupling (μn n) μ)) l (𝓝 0) := by
  simp_rw [realCouplingCost_realQuantileCoupling]
  apply tendsto_integral_abs_sub_of_ae_of_integral_abs realCouplingUniform
    (fun n u => realQuantile (μn n) u) (realQuantile μ)
    (fun n => (integrable_comp_realQuantile (μn n) (fun x => x) (hfirstn n).aestronglyMeasurable).mpr (hfirstn n))
    ((integrable_comp_realQuantile μ (fun x => x) hfirst.aestronglyMeasurable).mpr hfirst)
    (Weakly.ae_tendsto_realQuantile μn μ hw)
  have hn (n : ι) := integral_comp_realQuantile (μn n) (fun x : ℝ => |x|) continuous_abs.aestronglyMeasurable
  have hμ := integral_comp_realQuantile μ (fun x : ℝ => |x|) continuous_abs.aestronglyMeasurable
  simpa only [hn, hμ] using habs

/-- The literal infimum of actual coupling costs tends to zero under weak
convergence and convergence of absolute first moments, for a nonatomic target. -/
theorem Weakly.tendsto_realWassersteinOne_of_integral_abs
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μn : ι → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    [NullSingletonClass (μ : Measure ℝ)]
    (hw : Weakly l (fun n => (μn n : Measure ℝ)) μ)
    (hfirstn : ∀ n, Integrable (fun x : ℝ => x) (μn n : Measure ℝ))
    (hfirst : Integrable (fun x : ℝ => x) (μ : Measure ℝ))
    (habs : Tendsto (fun n => ∫ x, |x| ∂(μn n : Measure ℝ)) l (𝓝 (∫ x, |x| ∂(μ : Measure ℝ)))) :
    Tendsto (fun n => realWassersteinOne (μn n) μ) l (𝓝 0) :=
  squeeze_zero (fun n => realWassersteinOne_nonneg (μn n) μ)
    (fun n => realWassersteinOne_le_cost (isRealCoupling_realQuantileCoupling (μn n) μ))
    (Weakly.tendsto_realQuantileCoupling_cost μn μ hw hfirstn hfirst habs)

/-- Uniform actual second moments upgrade weak convergence to literal W₁
convergence. Only finite target second moment is needed in addition; its bound
need not equal the family bound. -/
theorem Weakly.tendsto_realWassersteinOne_of_secondMoment
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μn : ι → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    [NullSingletonClass (μ : Measure ℝ)]
    (hw : Weakly l (fun n => (μn n : Measure ℝ)) μ)
    (h2n : ∀ n, Integrable (fun x : ℝ => x ^ 2) (μn n : Measure ℝ))
    (h2 : Integrable (fun x : ℝ => x ^ 2) (μ : Measure ℝ))
    (M : ℝ) (hMn : ∀ n, (∫ x : ℝ, x ^ 2 ∂(μn n : Measure ℝ)) ≤ M) :
    Tendsto (fun n => realWassersteinOne (μn n) μ) l (𝓝 0) := by
  apply Weakly.tendsto_realWassersteinOne_of_integral_abs μn μ hw
    (fun n => integrable_id_of_integrable_sq (μn n) (h2n n))
    (integrable_id_of_integrable_sq μ h2)
  have habs : LipschitzWith 1 (fun x : ℝ => |x|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  apply hw.tendsto_integral_lipschitz_of_secondMoment (fun _ => inferInstance) inferInstance h2n h2
    (max M (∫ x : ℝ, x ^ 2 ∂(μ : Measure ℝ)))
    (fun n => (hMn n).trans (le_max_left _ _)) (le_max_right _ _) 1 (fun x => |x|) habs

/-- The target second moment is finite automatically: quantile convergence and
Fatou pass the uniform source second-moment bound to the actual target law. -/
theorem Weakly.integrable_sq_of_uniform_secondMoment
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [NeBot l]
    (μn : ι → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    [NullSingletonClass (μ : Measure ℝ)]
    (hw : Weakly l (fun n => (μn n : Measure ℝ)) μ)
    (h2n : ∀ n, Integrable (fun x : ℝ => x ^ 2) (μn n : Measure ℝ))
    (M : ℝ) (hMn : ∀ n, (∫ x : ℝ, x ^ 2 ∂(μn n : Measure ℝ)) ≤ M) :
    Integrable (fun x : ℝ => x ^ 2) (μ : Measure ℝ) := by
  have hq2 (n : ι) : Integrable (fun u => (realQuantile (μn n) u) ^ 2) realCouplingUniform :=
    (integrable_comp_realQuantile (μn n) (fun x : ℝ => x ^ 2) (h2n n).aestronglyMeasurable).mpr (h2n n)
  have hbound (n : ι) : (∫⁻ u, ENNReal.ofReal ((realQuantile (μn n) u) ^ 2) ∂realCouplingUniform) ≤
      ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hq2 n) (ae_of_all _ (fun u => sq_nonneg _)),
      integral_comp_realQuantile (μn n) (fun x : ℝ => x ^ 2) (h2n n).aestronglyMeasurable]
    exact ENNReal.ofReal_le_ofReal (hMn n)
  have hae := Weakly.ae_tendsto_realQuantile μn μ hw
  have he : ∀ᵐ u ∂realCouplingUniform,
      liminf (fun n => ENNReal.ofReal ((realQuantile (μn n) u) ^ 2)) l =
        ENNReal.ofReal ((realQuantile μ u) ^ 2) := by
    filter_upwards [hae] with u hu
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hu.pow 2)
    exact hh.liminf_eq
  have hfatou : (∫⁻ u, ENNReal.ofReal ((realQuantile μ u) ^ 2) ∂realCouplingUniform) ≤ ENNReal.ofReal M := by
    rw [← lintegral_congr_ae he]
    apply (lintegral_liminf_le' (fun n => ((aemeasurable_realQuantile (μn n)).pow_const 2).ennreal_ofReal)).trans
    have hh : liminf (fun n => ∫⁻ u, ENNReal.ofReal ((realQuantile (μn n) u) ^ 2)
        ∂realCouplingUniform) l ≤ liminf (fun _ : ι => ENNReal.ofReal M) l :=
      liminf_le_liminf (Eventually.of_forall hbound)
    simpa only [liminf_const] using hh
  have hi : Integrable (fun u => (realQuantile μ u) ^ 2) realCouplingUniform := by
    refine ⟨((aemeasurable_realQuantile μ).pow_const 2).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun u => sq_nonneg _))).mpr
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  exact (integrable_comp_realQuantile μ (fun x : ℝ => x ^ 2) (by fun_prop)).mp hi

/-- The exact W₁ supplement: weak convergence and uniformly bounded actual
second moments imply convergence of the literal coupling-cost infimum, with
no target moment assumption. The target is required to be nonatomic. -/
theorem Weakly.tendsto_realWassersteinOne_of_uniform_secondMoment
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [NeBot l]
    (μn : ι → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    [NullSingletonClass (μ : Measure ℝ)]
    (hw : Weakly l (fun n => (μn n : Measure ℝ)) μ)
    (h2n : ∀ n, Integrable (fun x : ℝ => x ^ 2) (μn n : Measure ℝ))
    (M : ℝ) (hMn : ∀ n, (∫ x : ℝ, x ^ 2 ∂(μn n : Measure ℝ)) ≤ M) :
    Tendsto (fun n => realWassersteinOne (μn n) μ) l (𝓝 0) :=
  Weakly.tendsto_realWassersteinOne_of_secondMoment μn μ hw h2n
    (Weakly.integrable_sq_of_uniform_secondMoment μn μ hw h2n M hMn) M hMn

/-- Explicit coupling witnesses with genuinely integrable costs tending to zero.
This is the primary transport statement behind the infimum corollary. -/
theorem Weakly.exists_realCouplings_cost_tendsto_zero
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [NeBot l]
    (μn : ι → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    [NullSingletonClass (μ : Measure ℝ)]
    (hw : Weakly l (fun n => (μn n : Measure ℝ)) μ)
    (h2n : ∀ n, Integrable (fun x : ℝ => x ^ 2) (μn n : Measure ℝ))
    (M : ℝ) (hMn : ∀ n, (∫ x : ℝ, x ^ 2 ∂(μn n : Measure ℝ)) ≤ M) :
    ∃ π : ι → ProbabilityMeasure (ℝ × ℝ),
      (∀ n, IsRealCoupling (π n) (μn n) μ) ∧
      (∀ n, Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) (π n : Measure (ℝ × ℝ))) ∧
      Tendsto (fun n => realCouplingCost (π n)) l (𝓝 0) := by
  have h2 := Weakly.integrable_sq_of_uniform_secondMoment μn μ hw h2n M hMn
  have hfirst := integrable_id_of_integrable_sq μ h2
  have hfirstn (n : ι) := integrable_id_of_integrable_sq (μn n) (h2n n)
  refine ⟨fun n => realQuantileCoupling (μn n) μ,
    fun n => isRealCoupling_realQuantileCoupling (μn n) μ,
    fun n => (isRealCoupling_realQuantileCoupling (μn n) μ).integrable_cost (hfirstn n) hfirst, ?_⟩
  apply Weakly.tendsto_realQuantileCoupling_cost μn μ hw hfirstn hfirst
  have habs : LipschitzWith 1 (fun x : ℝ => |x|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  exact hw.tendsto_integral_lipschitz_of_secondMoment (fun _ => inferInstance) inferInstance h2n h2
    (max M (∫ x : ℝ, x ^ 2 ∂(μ : Measure ℝ)))
    (fun n => (hMn n).trans (le_max_left _ _)) (le_max_right _ _) 1 (fun x => |x|) habs

end HeatFlow
