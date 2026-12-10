module

public import HeatFlow.PlanarDiskSmoothingDeficit
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace HeatFlow

/-- An almost-everywhere majorant and uniform lower bounds for the smoothed
functions imply local L¹ convergence. The disk estimate handles the logarithmic
singularities without requiring values at their poles. -/
theorem tendsto_integral_abs_sub_of_diskAverage_lower {ι : Type*} (l : Filter ι)
    {U : Set ℂ} (hU : IsOpen U) {f : ι → ℂ → ℝ} (hf : ∀ i, Measurable (f i))
    (hfI : ∀ i, LocallyIntegrable (f i) volume) {V : ℂ → ℝ} (hV : Continuous V)
    (hupper : ∀ ε > 0, ∀ᶠ i in l, ∀ᵐ z ∂volume, f i z ≤ V z + ε)
    (hlower : ∀ R > 0, ∀ K : Set ℂ, IsCompact K → K ⊆ U →
      ∀ ε > 0, ∀ᶠ i in l, ∀ b ∈ K,
        V b - ε ≤ (Real.pi * R ^ 2)⁻¹ * (∫ z in ball b R, f i z))
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun i => ∫ z in K, |f i z - V z|) l (𝓝 0) := by
  obtain ⟨d, hd, hdU⟩ := hK.exists_cthickening_subset_open hU hKU
  let L := cthickening (d / 2) K
  let M := cthickening d K
  have hL : IsCompact L := hK.cthickening
  have hM : IsCompact M := hK.cthickening
  have hLM : L ⊆ M := cthickening_mono (by linarith) K
  have hLU : L ⊆ U := hLM.trans hdU
  let mK := (volume K).toReal
  let mL := (volume L).toReal
  have hmK : 0 ≤ mK := ENNReal.toReal_nonneg
  have hmL : 0 ≤ mL := ENNReal.toReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (8 * (mL + mK + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : 3 * δ * mL + δ * mK < ε := by
    have h0 : 0 < 8 * (mL + mK + 1) := by positivity
    calc
      _ < 8 * δ * (mL + mK + 1) := by nlinarith
      _ = _ := by dsimp [δ]; field_simp
  obtain ⟨r₀, hr₀, hVnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hM.uniformContinuousOn_of_continuous hV.continuousOn) δ hδ
  let R := min (d / 2) (r₀ / 2)
  have hR : 0 < R := lt_min (by linarith) (by linarith)
  have hRd : R ≤ d / 2 := min_le_left _ _
  have hRr : R < r₀ := (min_le_right _ _).trans_lt (by linarith)
  have hcover : ∀ z ∈ K, ball z R ⊆ L := by
    intro z hz
    exact ball_subset_closedBall.trans
      ((closedBall_subset_cthickening hz R).trans (cthickening_mono hRd K))
  have hballM (b : ℂ) (hb : b ∈ L) : ball b R ⊆ M := by
    intro z hz
    have hb' : b ∈ ⋃ x ∈ K, closedBall x (d/2) := by
      have h : cthickening (d / 2) K = ⋃ x ∈ K, closedBall x (d / 2) :=
        hK.cthickening_eq_biUnion_closedBall (by linarith)
      exact h ▸ hb
    obtain ⟨x, hx, hbx⟩ := mem_iUnion₂.mp hb'
    have hz' : z ∈ closedBall x d := by
      have h1 : dist z b < R := hz
      have h2 : dist b x ≤ d/2 := hbx
      exact (dist_triangle z b x).trans (by linarith)
    exact closedBall_subset_cthickening hx d hz'
  let A := Real.pi * R ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have vI : LocallyIntegrable V volume := hV.locallyIntegrable
  have hVavg (b : ℂ) (hb : b ∈ L) :
      A⁻¹ * (∫ z in ball b R, V z) ≤ V b + δ := by
    have hI := (vI.integrableOn_isCompact (isCompact_closedBall b R)).mono_set ball_subset_closedBall
    have hIc : IntegrableOn (fun _ : ℂ => V b + δ) (ball b R) volume :=
      integrableOn_const (ne_of_lt (measure_lt_top_of_subset ball_subset_closedBall
        ((isCompact_closedBall b R).measure_lt_top.ne)))
    have hmono := setIntegral_mono_on hI hIc measurableSet_ball (fun z hz => by
      have hh := hVnear z (hballM b hb hz) b (hLM hb) ((mem_ball.mp hz).trans hRr)
      rw [Real.dist_eq] at hh
      linarith [le_abs_self (V z - V b)])
    rw [setIntegral_const, real_volume_complex_ball b R hR, smul_eq_mul] at hmono
    calc
      _ ≤ A⁻¹ * (A * (V b + δ)) := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hA.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]
  filter_upwards [hupper δ hδ, hlower R hR L hL hLU δ hδ] with i hi hi'
  let D (z : ℂ) := V z + δ - f i z
  have hD : Measurable D := (hV.measurable.add measurable_const).sub (hf i)
  have hDI : LocallyIntegrable D volume :=
    (vI.add (locallyIntegrable_const δ)).sub (hfI i)
  have hD0 : ∀ᵐ z ∂volume, 0 ≤ D z := hi.mono fun _ hz => sub_nonneg.mpr hz
  have hDavg (b : ℂ) (hb : b ∈ L) :
      A⁻¹ * (∫ z in ball b R, D z) ≤ 3 * δ := by
    let ν := (volume : Measure ℂ).restrict (ball b R)
    have hV' := (vI.integrableOn_isCompact (isCompact_closedBall b R)).mono_set ball_subset_closedBall
    have hδ' : Integrable (fun _ : ℂ => δ) ν :=
      integrableOn_const (ne_of_lt (measure_lt_top_of_subset ball_subset_closedBall
        ((isCompact_closedBall b R).measure_lt_top.ne)))
    have hf' := ((hfI i).integrableOn_isCompact (isCompact_closedBall b R)).mono_set ball_subset_closedBall
    have hsum : Integrable (fun z => V z + δ) ν := hV'.add hδ'
    change A⁻¹ * (∫ z in ball b R, (V z + δ) - f i z) ≤ _
    rw [integral_sub hsum hf', integral_add hV' hδ', setIntegral_const,
      real_volume_complex_ball b R hR, smul_eq_mul, mul_sub, mul_add]
    have he : A⁻¹ * (A * δ) = δ := by rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]
    change A⁻¹ * (∫ z in ball b R, V z) + A⁻¹ * (A * δ) -
      A⁻¹ * (∫ z in ball b R, f i z) ≤ _
    rw [he]
    exact by linarith [hVavg b hb, hi' b hb]
  have hdef := integral_deficit_le_of_diskAverage_le hK hL R hR hcover hD hDI hD0
    (show 0 ≤ 3 * δ by positivity) hDavg
  have hdiff : IntegrableOn (fun z => |f i z - V z|) K volume :=
    ((hfI i).sub vI).integrableOn_isCompact hK |>.abs
  have hKδ : IntegrableOn (fun _ : ℂ => δ) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  have hKsum : IntegrableOn (fun z => D z + δ) K volume :=
    (hDI.integrableOn_isCompact hK).add hKδ
  have hmost : (∫ z in K, |f i z - V z|) ≤ ∫ z in K, D z + δ := by
    apply integral_mono_ae hdiff hKsum
    filter_upwards [ae_restrict_of_ae hi] with z hz
    apply abs_le.mpr
    change -(V z + δ - f i z + δ) ≤ f i z - V z ∧ f i z - V z ≤ V z + δ - f i z + δ
    constructor <;> linarith
  rw [integral_add (hDI.integrableOn_isCompact hK) hKδ, setIntegral_const, smul_eq_mul] at hmost
  have hnonneg : 0 ≤ ∫ z in K, |f i z - V z| := integral_nonneg (fun _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  change (∫ z in K, D z) ≤ 3 * δ * mL at hdef
  change (∫ z in K, |f i z - V z|) ≤ (∫ z in K, D z) + mK * δ at hmost
  rw [mul_comm mK δ] at hmost
  exact (hmost.trans (add_le_add hdef le_rfl)).trans_lt hsmall

end HeatFlow
