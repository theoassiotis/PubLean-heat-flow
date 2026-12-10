module

public import HeatFlow.WeightedBernsteinWalsh
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Topology.Order.Compact

/-! Exterior maximum control for the actual weighted polynomial modulus.
This module builds on verified infinity normalization and exact local circle means. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Bornology Polynomial Metric
open scoped Topology

namespace HeatFlow

/-- The elementary quadratic circle mean needed for a strict maximum perturbation. -/
theorem circleAverage_norm_sq (c : ℂ) (R : ℝ) (hR : 0 < R) :
    Real.circleAverage (fun z : ℂ => ‖z‖ ^ 2) c R = ‖c‖ ^ 2 + R ^ 2 := by
  let f : ℂ → ℝ := fun z => 2 * (star c * z).re - ‖c‖ ^ 2 + R ^ 2
  have he : EqOn (fun z : ℂ => ‖z‖ ^ 2) f (sphere c |R|) := by
    intro z hz
    have hd : ‖z-c‖ ^ 2 = R ^ 2 := by
      rw [← dist_eq_norm, mem_sphere.mp hz, abs_of_pos hR]
    have hident : ‖z-c‖ ^ 2 = ‖z‖ ^ 2 + ‖c‖ ^ 2 - 2 * (star c * z).re := by
      simp only [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.mul_re]
      ring
    change ‖z‖ ^ 2 = 2 * (star c * z).re - ‖c‖ ^ 2 + R ^ 2
    linarith
  rw [Real.circleAverage_congr_sphere he]
  have hd : Differentiable ℂ (fun z : ℂ => star c * z) := by fun_prop
  have ha : DiffContOnCl ℂ (fun z : ℂ => star c * z) (ball c |R|) := hd.diffContOnCl
  have hci : CircleIntegrable (fun z : ℂ => star c * z) c R := by
    apply ContinuousOn.circleIntegrable'
    fun_prop
  have hmean : Real.circleAverage (fun z : ℂ => (star c * z).re) c R = ‖c‖ ^ 2 := by
    rw [← show (Complex.reCLM : ℂ →L[ℝ] ℝ) ∘ (fun z : ℂ => star c * z) =
      (fun z : ℂ => (star c * z).re) from rfl,
      Complex.reCLM.circleAverage_comp_comm hci, ha.circleAverage]
    change (star c * c).re = ‖c‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, Complex.mul_re]
  have hreal : CircleIntegrable (fun z : ℂ => (star c * z).re) c R := by
    apply ContinuousOn.circleIntegrable'
    fun_prop
  have hi₁ : CircleIntegrable (fun z : ℂ => 2 * (star c * z).re) c R := hreal.const_mul 2
  have hi₂ : CircleIntegrable (fun z : ℂ => 2 * (star c * z).re - ‖c‖ ^ 2) c R :=
    hi₁.sub (circleIntegrable_const (‖c‖ ^ 2) c R)
  change Real.circleAverage ((fun z : ℂ => (2 : ℝ) * (star c * z).re - ‖c‖ ^ 2) +
    (fun _ : ℂ => R ^ 2)) c R = _
  rw [Real.circleAverage_add hi₂ (circleIntegrable_const (R ^ 2) c R)]
  rw [Real.circleAverage_const]
  change Real.circleAverage ((fun z : ℂ => (2 : ℝ) * (star c * z).re) -
    (fun _ : ℂ => ‖c‖ ^ 2)) c R + R ^ 2 = _
  rw [Real.circleAverage_sub hi₁ (circleIntegrable_const (‖c‖ ^ 2) c R)]
  rw [Real.circleAverage_const]
  change Real.circleAverage (fun z : ℂ => (2 : ℝ) • (star c * z).re) c R -
    ‖c‖ ^ 2 + R ^ 2 = _
  rw [Real.circleAverage_fun_smul, hmean]
  change 2 * ‖c‖ ^ 2 - ‖c‖ ^ 2 + R ^ 2 = _
  ring

/-- A continuous nonnegative function with logarithmic circle means has no excess
above its compact boundary values and its unit limit at infinity. -/
theorem le_of_local_log_circle_mean (F : ℂ → ℝ) (hF : Continuous F)
    (hpos : ∀ z, 0 ≤ F z) (hlim : Tendsto F (cobounded ℂ) (𝓝 1))
    (K : Set ℂ) (C : ℝ) (hC : 1 ≤ C) (hbound : ∀ z ∈ K, F z ≤ C)
    (hlocal : ∀ c ∉ K, 0 < F c → ∀ s > 0, ∃ r, 0 < r ∧ r < s ∧
      (∀ z ∈ closedBall c r, 0 < F z) ∧ CircleIntegrable (fun z => Real.log (F z)) c r ∧
      Real.circleAverage (fun z => Real.log (F z)) c r = Real.log (F c)) :
    ∀ z, F z ≤ C := by
  intro z₀
  by_contra hz₀
  have hz₀ : C < F z₀ := lt_of_not_ge hz₀
  let B := (C + F z₀) / 2
  have hCB : C < B := by dsimp [B]; linarith
  have hBF : B < F z₀ := by dsimp [B]; linarith
  have hB : 0 < B := by linarith
  have he : ∀ᶠ z : ℂ in cobounded ℂ, F z < B :=
    hlim.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < B))
  obtain ⟨A, _, hA⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp he
  let L := max A ‖z₀‖ + 1
  have hL : 0 < L := by dsimp [L]; linarith [le_max_right A ‖z₀‖, norm_nonneg z₀]
  have hzL : ‖z₀‖ ≤ L := by dsimp [L]; linarith [le_max_right A ‖z₀‖]
  have hAL : A < L := by dsimp [L]; linarith [le_max_left A ‖z₀‖]
  have hdlim : Tendsto (fun d : ℝ => B * Real.exp (d * L ^ 2)) (𝓝 0) (𝓝 B) := by
    have hdcont : Continuous (fun d : ℝ => B * Real.exp (d * L ^ 2)) := by fun_prop
    simpa only [zero_mul, Real.exp_zero, mul_one] using hdcont.tendsto (0 : ℝ)
  have hdmem := hdlim.eventually (Iio_mem_nhds hBF)
  obtain ⟨η, hη, hηball⟩ := Metric.mem_nhds_iff.mp hdmem
  let δ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδbound : B * Real.exp (δ * L ^ 2) < F z₀ := by
    apply hηball
    simpa [Metric.mem_ball, Real.dist_eq, δ, abs_of_pos hη] using (show η / 2 < η by linarith)
  let G : ℂ → ℝ := fun z => F z * Real.exp (δ * ‖z‖ ^ 2)
  have hG : Continuous G := hF.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  have hGbound (z : ℂ) (hz : ‖z‖ ≤ L) (hFz : F z ≤ B) : G z < F z₀ := by
    apply lt_of_le_of_lt _ hδbound
    dsimp [G]
    apply mul_le_mul hFz (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hB.le
    exact mul_le_mul_of_nonneg_left (sq_le_sq₀ (norm_nonneg _) hL.le |>.mpr hz) hδ.le
  have hzmem : z₀ ∈ closedBall (0 : ℂ) L := by simpa using hzL
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) L).exists_isMaxOn ⟨z₀, hzmem⟩ hG.continuousOn
  have hcle : ‖c‖ ≤ L := by simpa using hc
  have hzG : F z₀ ≤ G z₀ := by
    dsimp [G]
    exact le_mul_of_one_le_right (hpos _) (Real.one_le_exp (mul_nonneg hδ.le (sq_nonneg _)))
  have hGc : F z₀ ≤ G c := hzG.trans (hmax hzmem)
  have hcK : c ∉ K := by
    intro hcK
    have := hGbound c hcle ((hbound c hcK).trans hCB.le)
    linarith
  have hcL : ‖c‖ < L := by
    by_contra hn
    have hnorm : ‖c‖ = L := le_antisymm hcle (le_of_not_gt hn)
    have hb : F c < B := hA (by change A ≤ ‖c‖; rw [hnorm]; exact hAL.le)
    have := hGbound c hcle hb.le
    linarith
  have hcpos : 0 < F c := by
    have : 0 < G c := lt_of_lt_of_le (by linarith) hGc
    exact (mul_pos_iff.mp this).resolve_right (by intro h; exact (not_lt_of_ge (Real.exp_nonneg _)) h.2) |>.1
  obtain ⟨r, hr, hrs, hrpos, hri, hrmean⟩ := hlocal c hcK hcpos (L - ‖c‖) (by linarith)
  have hcircle (z : ℂ) (hz : z ∈ sphere c |r|) :
      Real.log (F z) + δ * ‖z‖ ^ 2 ≤ Real.log (F c) + δ * ‖c‖ ^ 2 := by
    have hdist : ‖z-c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm, abs_of_pos hr] using hz
    have hzball : z ∈ closedBall c r := by simp [Metric.mem_closedBall, dist_eq_norm, hdist]
    have hzL : z ∈ closedBall (0 : ℂ) L := by
      have hn := norm_add_le (z-c) c
      have : ‖z‖ ≤ L := by rw [sub_add_cancel] at hn; linarith
      simpa using this
    have hm := Real.log_le_log (mul_pos (hrpos z hzball) (Real.exp_pos _)) (hmax hzL)
    dsimp [G] at hm
    rw [Real.log_mul (ne_of_gt (hrpos z hzball)) (Real.exp_ne_zero _),
      Real.log_mul hcpos.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hm
    exact hm
  have hqi : CircleIntegrable (fun z : ℂ => δ * ‖z‖ ^ 2) c r := by
    apply ContinuousOn.circleIntegrable'
    fun_prop
  have hsum : CircleIntegrable (fun z => Real.log (F z) + δ * ‖z‖ ^ 2) c r := hri.add hqi
  have hmeanle := Real.circleAverage_mono_on_of_le_circle hsum hcircle
  change Real.circleAverage ((fun z => Real.log (F z)) + (fun z : ℂ => δ * ‖z‖ ^ 2)) c r ≤ _ at hmeanle
  rw [Real.circleAverage_add hri hqi, hrmean] at hmeanle
  change Real.log (F c) + Real.circleAverage (fun z : ℂ => δ • ‖z‖ ^ 2) c r ≤ _ at hmeanle
  rw [Real.circleAverage_fun_smul, circleAverage_norm_sq c r hr] at hmeanle
  change Real.log (F c) + δ * (‖c‖ ^ 2 + r ^ 2) ≤ _ at hmeanle
  nlinarith [mul_pos hδ (sq_pos_of_pos hr)]

/-- The actual weighted modulus satisfies the local mean hypotheses, with no
regularity assumptions on the compact probability beyond continuity of its potential. -/
theorem weightedPolynomialModulus_local_log_circle_mean
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (hU : Continuous (logPotential μ)) (N : ℕ) (p : Polynomial ℂ)
    (K : Set ℂ) (hK : IsClosed K) (hsupp : ∀ x ∈ μ.support, (x : ℂ) ∈ K)
    (c : ℂ) (hc : c ∉ K) (hcpos : 0 < weightedPolynomialModulus μ N p c)
    (s : ℝ) (hs : 0 < s) :
    ∃ r, 0 < r ∧ r < s ∧
      (∀ z ∈ closedBall c r, 0 < weightedPolynomialModulus μ N p z) ∧
      CircleIntegrable (fun z => Real.log (weightedPolynomialModulus μ N p z)) c r ∧
      Real.circleAverage (fun z => Real.log (weightedPolynomialModulus μ N p z)) c r =
        Real.log (weightedPolynomialModulus μ N p c) := by
  have hcroot : p.eval c ≠ 0 := by
    intro he
    simp [weightedPolynomialModulus, he] at hcpos
  have hO : IsOpen (Kᶜ ∩ {z : ℂ | p.eval z ≠ 0}) :=
    hK.isOpen_compl.inter (isClosed_singleton.isOpen_compl.preimage p.continuous)
  obtain ⟨e, he, heO⟩ := Metric.isOpen_iff.mp hO c ⟨hc, hcroot⟩
  let r := min e s / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < e := by dsimp [r]; linarith [min_le_left e s]
  have hrs : r < s := by dsimp [r]; linarith [min_le_right e s]
  have hrO : closedBall c r ⊆ Kᶜ ∩ {z : ℂ | p.eval z ≠ 0} :=
    (closedBall_subset_ball hre).trans heO
  have hrroot : ∀ z ∈ closedBall c r, p.eval z ≠ 0 := fun z hz => (hrO hz).2
  have hrpos : ∀ z ∈ closedBall c r, 0 < weightedPolynomialModulus μ N p z := by
    intro z hz
    exact mul_pos (norm_pos_iff.mpr (hrroot z hz)) (Real.exp_pos _)
  have hsep : ∀ x ∈ μ.support, r < ‖c - (x : ℂ)‖ := by
    intro x hx
    have hn : (x : ℂ) ∉ ball c e := by
      intro hh
      exact (heO hh).1 (hsupp x hx)
    have hb : e ≤ ‖c - (x : ℂ)‖ := by
      have hn' : ¬ ‖c - (x : ℂ)‖ < e := by
        simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hn
      exact not_lt.mp hn'
    exact hre.trans_le hb
  have hlogeq (z : ℂ) (hz : z ∈ closedBall c r) :
      Real.log (weightedPolynomialModulus μ N p z) =
        Real.log ‖p.eval z‖ - (N : ℝ) * logPotential μ z := by
    rw [weightedPolynomialModulus, Real.log_mul (norm_ne_zero_iff.mpr (hrroot z hz))
      (Real.exp_ne_zero _), Real.log_exp]
    ring
  refine ⟨r, hr, hrs, hrpos, ?_, ?_⟩
  · apply ContinuousOn.circleIntegrable'
    apply ((continuous_weightedPolynomialModulus μ hU N p).continuousOn.log
      (fun z hz => (hrpos z hz).ne')).mono
    simpa only [abs_of_pos hr] using (sphere_subset_closedBall : sphere c r ⊆ closedBall c r)
  · rw [Real.circleAverage_congr_sphere (fun z hz => hlogeq z (by
        simpa only [abs_of_pos hr] using (sphere_subset_closedBall hz))),
      circleAverage_log_weightedPolynomial_of_avoids μ hμ N p c r hr hsep hrroot,
      hlogeq c (mem_closedBall_self hr.le)]

/-- Weighted Bernstein--Walsh with the unit value at infinity retained explicitly. -/
theorem weightedPolynomialModulus_le_of_boundary
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (hU : Continuous (logPotential μ)) (N : ℕ) {p : Polynomial ℂ}
    (hp : p.Monic) (hdegree : p.natDegree = N)
    (K : Set ℂ) (hK : IsClosed K) (hsupp : ∀ x ∈ μ.support, (x : ℂ) ∈ K)
    (C : ℝ) (hC : 1 ≤ C) (hbound : ∀ z ∈ K, weightedPolynomialModulus μ N p z ≤ C) :
    ∀ z, weightedPolynomialModulus μ N p z ≤ C := by
  apply le_of_local_log_circle_mean (weightedPolynomialModulus μ N p)
    (continuous_weightedPolynomialModulus μ hU N p)
    (fun z => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    (tendsto_weightedPolynomialModulus_one μ hμ N hp hdegree) K C hC hbound
  exact weightedPolynomialModulus_local_log_circle_mean μ hμ hU N p K hK hsupp

/-- Global control by the compact boundary supremum and the monic unit value at infinity. -/
theorem weightedPolynomialModulus_le_max_one_sup
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (hU : Continuous (logPotential μ)) (N : ℕ) {p : Polynomial ℂ}
    (hp : p.Monic) (hdegree : p.natDegree = N)
    (K : Set ℂ) (hK : IsCompact K) (hsupp : ∀ x ∈ μ.support, (x : ℂ) ∈ K) (z : ℂ) :
    weightedPolynomialModulus μ N p z ≤
      max 1 (sSup (weightedPolynomialModulus μ N p '' K)) := by
  apply weightedPolynomialModulus_le_of_boundary μ hμ hU N hp hdegree K hK.isClosed hsupp
    (max 1 (sSup (weightedPolynomialModulus μ N p '' K))) (le_max_left _ _)
  intro w hw
  exact (le_csSup (hK.bddAbove_image
    (continuous_weightedPolynomialModulus μ hU N p).continuousOn)
    (mem_image_of_mem _ hw)).trans (le_max_right _ _)

end HeatFlow
