module

public import HeatFlow.WeakConvergence
public import HeatFlow.RegularizedLogBounds
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Weak convergence plus uniformly bounded second moments controls unbounded
Lipschitz tests. The weak spectral law and moment bounds remain explicit
hypotheses; no Wasserstein identity or random-matrix limit theorem is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal

namespace HeatFlow

private def realClip (R x : ℝ) : ℝ := max (-R) (min R x)

private theorem abs_realClip_le (R : ℝ) (hR : 0 ≤ R) (x : ℝ) : |realClip R x| ≤ R := by
  apply abs_le.mpr
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private theorem realClip_error_le (R : ℝ) (hR : 0 < R) (x : ℝ) :
    |x - realClip R x| ≤ x ^ 2 / R := by
  by_cases hlo : x ≤ -R
  · rw [realClip, min_eq_right (by linarith : x ≤ R), max_eq_left hlo,
      abs_of_nonpos (by linarith : x - -R ≤ 0)]
    apply (le_div_iff₀ hR).mpr
    nlinarith [sq_nonneg (x + R), sq_nonneg x, sq_nonneg R]
  · by_cases hhi : R ≤ x
    · rw [realClip, min_eq_left hhi, max_eq_right (by linarith : -R ≤ R),
        abs_of_nonneg (sub_nonneg.mpr hhi)]
      apply (le_div_iff₀ hR).mpr
      nlinarith [sq_nonneg (x - R), sq_nonneg x, sq_nonneg R]
    · rw [realClip, min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo),
        sub_self, abs_zero]
      exact div_nonneg (sq_nonneg x) hR.le

private def lipschitzClipBCF (K : ℝ≥0) (f : ℝ → ℝ) (hf : LipschitzWith K f)
    (R : ℝ) (hR : 0 ≤ R) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => f (realClip R x), hf.continuous.comp (by
      unfold realClip
      fun_prop)⟩ ((K : ℝ) * (2 * R)) (by
        intro x y
        apply (hf.dist_le_mul _ _).trans
        apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
        rw [Real.dist_eq]
        calc
          |realClip R x - realClip R y| ≤ |realClip R x| + |realClip R y| := abs_sub _ _
          _ ≤ R + R := add_le_add (abs_realClip_le R hR x) (abs_realClip_le R hR y)
          _ = 2 * R := by ring)

/-- A finite second moment supplies the first moment by an elementary growth bound. -/
theorem integrable_id_of_integrable_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) : Integrable (fun x : ℝ => x) μ := by
  refine ((integrable_const (1 : ℝ)).add h2).mono' (by fun_prop) ?_
  filter_upwards [] with x
  change |x| ≤ 1 + x ^ 2
  have hs := sq_nonneg (|x| - 1)
  nlinarith [sq_abs x]

/-- Every Lipschitz real test is integrable under a finite measure with finite second moment. -/
theorem integrable_lipschitz_of_integrable_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) (K : ℝ≥0) (f : ℝ → ℝ)
    (hf : LipschitzWith K f) : Integrable f μ := by
  have hfirst := integrable_id_of_integrable_sq μ h2
  have hbound (x : ℝ) : ‖f x‖ ≤ |f 0| + (K : ℝ) * |x| := by
    have h := hf.dist_le_mul x 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
    rw [Real.norm_eq_abs]
    calc
      |f x| ≤ |f x - f 0| + |f 0| := by
        simpa only [sub_add_cancel] using abs_add_le (f x - f 0) (f 0)
      _ ≤ (K : ℝ) * |x| + |f 0| := add_le_add h le_rfl
      _ = _ := add_comm _ _
  have hb : Integrable (fun x : ℝ => |f 0| + (K : ℝ) * |x|) μ :=
    (integrable_const _).add (hfirst.abs.const_mul _)
  exact hb.mono' hf.continuous.aestronglyMeasurable (ae_of_all _ hbound)

private theorem lipschitz_clip_error (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) (K : ℝ≥0) (f : ℝ → ℝ)
    (hf : LipschitzWith K f) (R : ℝ) (hR : 0 < R) :
    |(∫ x, f x ∂μ) - ∫ x, f (realClip R x) ∂μ| ≤
      (K : ℝ) / R * ∫ x : ℝ, x ^ 2 ∂μ := by
  have hF := integrable_lipschitz_of_integrable_sq μ h2 K f hf
  have hC : Integrable (fun x => f (realClip R x)) μ :=
    BoundedContinuousFunction.integrable μ (lipschitzClipBCF K f hf R hR.le)
  have hp (x : ℝ) : |f x - f (realClip R x)| ≤ (K : ℝ) / R * x ^ 2 := by
    calc
      _ ≤ (K : ℝ) * |x - realClip R x| := by simpa only [Real.dist_eq] using hf.dist_le_mul x (realClip R x)
      _ ≤ (K : ℝ) * (x ^ 2 / R) := mul_le_mul_of_nonneg_left (realClip_error_le R hR x) K.coe_nonneg
      _ = _ := by ring
  rw [← integral_sub hF hC]
  calc
    _ ≤ ∫ x, |f x - f (realClip R x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ, (K : ℝ) / R * x ^ 2 ∂μ :=
      integral_mono (hF.sub hC).abs (h2.const_mul _) hp
    _ = _ := integral_const_mul _ _

/-- Uniform second moments upgrade the weak convergence to every Lipschitz test.
All probability, weak convergence, and second-moment hypotheses are displayed. -/
theorem Weakly.tendsto_integral_lipschitz_of_secondMoment
    {ι : Type*} {l : Filter ι} {μn : ι → Measure ℝ} {μ : Measure ℝ} (hw : Weakly l μn μ)
    (hprob : ∀ n, IsProbabilityMeasure (μn n)) (hμ : IsProbabilityMeasure μ)
    (h2n : ∀ n, Integrable (fun x : ℝ => x ^ 2) (μn n))
    (h2μ : Integrable (fun x : ℝ => x ^ 2) μ)
    (M : ℝ) (hMn : ∀ n, (∫ x : ℝ, x ^ 2 ∂μn n) ≤ M)
    (hMμ : (∫ x : ℝ, x ^ 2 ∂μ) ≤ M)
    (K : ℝ≥0) (f : ℝ → ℝ) (hf : LipschitzWith K f) :
    Tendsto (fun n => ∫ x, f x ∂μn n) l (𝓝 (∫ x, f x ∂μ)) := by
  have := hμ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  have hz : Tendsto (fun R : ℝ => (K : ℝ) / R * M) atTop (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun R : ℝ => R) atTop atTop).const_div_atTop
      (K : ℝ)).mul_const M
  have hsmall : ∀ᶠ R : ℝ in atTop, (K : ℝ) / R * M < ε / 3 :=
    hz.eventually (gt_mem_nhds hε3)
  obtain ⟨R, hR, hsmallR⟩ := ((eventually_gt_atTop (0 : ℝ)).and hsmall).exists
  have hclip := hw (lipschitzClipBCF K f hf R hR.le)
  have hc_event := Metric.tendsto_nhds.mp hclip (ε / 3) hε3
  filter_upwards [hc_event] with m hc
  have := hprob m
  have hEₙ := (lipschitz_clip_error (μn m) (h2n m) K f hf R hR).trans
    (mul_le_mul_of_nonneg_left (hMn m) (div_nonneg K.coe_nonneg hR.le))
  have hEμ := (lipschitz_clip_error μ h2μ K f hf R hR).trans
    (mul_le_mul_of_nonneg_left hMμ (div_nonneg K.coe_nonneg hR.le))
  change dist (∫ x, f (realClip R x) ∂μn m) (∫ x, f (realClip R x) ∂μ) < ε / 3 at hc
  rw [Real.dist_eq] at hc ⊢
  have ht := abs_sub_le (∫ x, f x ∂μn m) (∫ x, f (realClip R x) ∂μn m) (∫ x, f x ∂μ)
  have ht' := abs_sub_le (∫ x, f (realClip R x) ∂μn m) (∫ x, f (realClip R x) ∂μ) (∫ x, f x ∂μ)
  rw [abs_sub_comm (∫ x, f (realClip R x) ∂μ) (∫ x, f x ∂μ)] at ht'
  linarith

/-- A fixed regularized logarithmic test is covered by the second-moment upgrade. -/
theorem Weakly.tendsto_integral_regularizedRealLogKernel_of_secondMoment
    {ι : Type*} {l : Filter ι} {μn : ι → Measure ℝ} {μ : Measure ℝ} (hw : Weakly l μn μ)
    (hprob : ∀ n, IsProbabilityMeasure (μn n)) (hμ : IsProbabilityMeasure μ)
    (h2n : ∀ n, Integrable (fun x : ℝ => x ^ 2) (μn n))
    (h2μ : Integrable (fun x : ℝ => x ^ 2) μ)
    (M : ℝ) (hMn : ∀ n, (∫ x : ℝ, x ^ 2 ∂μn n) ≤ M)
    (hMμ : (∫ x : ℝ, x ^ 2 ∂μ) ≤ M) (T : ℝ) (z : ℂ) :
    Tendsto (fun n => ∫ y, regularizedRealLogKernel T z y ∂μn n) l
      (𝓝 (∫ y, regularizedRealLogKernel T z y ∂μ)) :=
  hw.tendsto_integral_lipschitz_of_secondMoment hprob hμ h2n h2μ M hMn hMμ
    ⟨Real.exp T, (Real.exp_pos T).le⟩ _ (regularizedRealLogKernel_lipschitz T z)

/-- The regularized logarithm is also `exp(T)`-Lipschitz in its complex spatial parameter. -/
theorem regularizedRealLogKernel_lipschitz_spatial (T y : ℝ) :
    LipschitzWith ⟨Real.exp T, (Real.exp_pos T).le⟩
      (fun z : ℂ => regularizedRealLogKernel T z y) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro z z'
  rw [Real.dist_eq, dist_eq_norm]
  change |Real.log (max ‖z - (y : ℂ)‖ (Real.exp (-T))) -
    Real.log (max ‖z' - (y : ℂ)‖ (Real.exp (-T)))| ≤ Real.exp T * ‖z - z'‖
  have hmax : |max ‖z - (y : ℂ)‖ (Real.exp (-T)) -
      max ‖z' - (y : ℂ)‖ (Real.exp (-T))| ≤
      |‖z - (y : ℂ)‖ - ‖z' - (y : ℂ)‖| := by
    simpa only [id_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.id.max_const (Real.exp (-T))).dist_le_mul
        ‖z - (y : ℂ)‖ ‖z' - (y : ℂ)‖
  have hnorm : |‖z - (y : ℂ)‖ - ‖z' - (y : ℂ)‖| ≤ ‖z - z'‖ := by
    have h := abs_norm_sub_norm_le (z - (y : ℂ)) (z' - (y : ℂ))
    rw [show (z - (y : ℂ)) - (z' - (y : ℂ)) = z - z' by ring] at h
    exact h
  calc
    _ ≤ (Real.exp (-T))⁻¹ *
        |max ‖z - (y : ℂ)‖ (Real.exp (-T)) - max ‖z' - (y : ℂ)‖ (Real.exp (-T))| :=
      abs_log_sub_log_le _ _ _ (Real.exp_pos (-T)) (le_max_right _ _) (le_max_right _ _)
    _ ≤ (Real.exp (-T))⁻¹ * ‖z - z'‖ :=
      mul_le_mul_of_nonneg_left (hmax.trans hnorm) (by positivity)
    _ = _ := by rw [Real.exp_neg, inv_inv]

/-- Averaging under a probability law preserves the uniform spatial Lipschitz constant. -/
theorem lipschitz_integral_regularizedRealLogKernel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ => x ^ 2) μ) (T : ℝ) :
    LipschitzWith ⟨Real.exp T, (Real.exp_pos T).le⟩
      (fun z : ℂ => ∫ y, regularizedRealLogKernel T z y ∂μ) := by
  have hf (z : ℂ) : Integrable (regularizedRealLogKernel T z) μ :=
    integrable_regularizedRealLogKernel_of_firstMoment μ (integrable_id_of_integrable_sq μ h2) T z
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro z z'
  rw [Real.dist_eq, ← integral_sub (hf z) (hf z')]
  calc
    _ ≤ ∫ y, |regularizedRealLogKernel T z y - regularizedRealLogKernel T z' y| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, Real.exp T * dist z z' ∂μ := by
      apply integral_mono ((hf z).sub (hf z')).abs (integrable_const _)
      intro y
      exact (regularizedRealLogKernel_lipschitz_spatial T y).dist_le_mul z z'
    _ = _ := by
      simp
      exact Or.inl rfl

/-- Common Lipschitz constants turn pointwise convergence into uniform convergence on compacts. -/
theorem tendstoUniformlyOn_of_lipschitz_pointwise {ι X : Type*} {l : Filter ι} [PseudoMetricSpace X]
    (F : ι → X → ℝ) (f : X → ℝ) (L : ℝ≥0)
    (hF : ∀ n, LipschitzWith L (F n)) (hf : LipschitzWith L f)
    (hp : ∀ x, Tendsto (fun n => F n x) l (𝓝 (f x)))
    (s : Set X) (hs : IsCompact s) : TendstoUniformlyOn F f l s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  have hδ : 0 < ε / (3 * ((L : ℝ) + 1)) := by positivity
  obtain ⟨t, _, ht, hcover⟩ := hs.finite_cover_balls hδ
  have hevent : ∀ᶠ n : ι in l, ∀ y ∈ t, dist (f y) (F n y) < ε / 3 := by
    apply ht.eventually_all.mpr
    intro y _
    have h := (hp y).eventually (Metric.ball_mem_nhds (f y) hε3)
    simpa only [Metric.mem_ball, dist_comm] using h
  filter_upwards [hevent] with n hn x hx
  have hxcover := hcover hx
  simp only [Set.mem_iUnion, Metric.mem_ball] at hxcover
  obtain ⟨y, hyt, hxy⟩ := hxcover
  have hsmall : (L : ℝ) * dist x y < ε / 3 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 3 * ((L : ℝ) + 1))).mp hxy
    have hd : 0 ≤ dist x y := dist_nonneg
    nlinarith
  have h1 := hf.dist_le_mul x y
  have h2 := (hF n).dist_le_mul y x
  rw [dist_comm y x] at h2
  have hmid := hn y hyt
  have htri := dist_triangle (f x) (f y) (F n x)
  have htri' := dist_triangle (f y) (F n y) (F n x)
  linarith

/-- Fixed-cutoff logarithmic averages converge uniformly on every compact set of spatial points.
This proves the specific family needed in the determinant bound without asserting a W₁ identity. -/
theorem Weakly.tendstoUniformlyOn_integral_regularizedRealLogKernel_of_secondMoment
    {ι : Type*} {l : Filter ι} {μn : ι → Measure ℝ} {μ : Measure ℝ} (hw : Weakly l μn μ)
    (hprob : ∀ n, IsProbabilityMeasure (μn n)) (hμ : IsProbabilityMeasure μ)
    (h2n : ∀ n, Integrable (fun x : ℝ => x ^ 2) (μn n))
    (h2μ : Integrable (fun x : ℝ => x ^ 2) μ)
    (M : ℝ) (hMn : ∀ n, (∫ x : ℝ, x ^ 2 ∂μn n) ≤ M)
    (hMμ : (∫ x : ℝ, x ^ 2 ∂μ) ≤ M) (T : ℝ) (s : Set ℂ) (hs : IsCompact s) :
    TendstoUniformlyOn (fun n z => ∫ y, regularizedRealLogKernel T z y ∂μn n)
      (fun z => ∫ y, regularizedRealLogKernel T z y ∂μ) l s := by
  have := hμ
  apply tendstoUniformlyOn_of_lipschitz_pointwise _ _
    ⟨Real.exp T, (Real.exp_pos T).le⟩
  · intro n
    have := hprob n
    exact lipschitz_integral_regularizedRealLogKernel (μn n) (h2n n) T
  · exact lipschitz_integral_regularizedRealLogKernel μ h2μ T
  · intro z
    exact hw.tendsto_integral_regularizedRealLogKernel_of_secondMoment hprob hμ h2n h2μ M hMn hMμ T z
  · exact hs

end HeatFlow
