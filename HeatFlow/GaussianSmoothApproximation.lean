module

public import HeatFlow.GaussianLipschitzConcentration
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Smooth approximation with the exact global Lipschitz constant, and passage
of centered Gaussian exponential bounds to uniformly approximated observables. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Metric ContinuousLinearMap ProbabilityTheory
open scoped Topology Convolution NNReal ContDiff

namespace HeatFlow

/-- Averaging against a nonnegative mass-one smooth bump preserves the global
Lipschitz constant exactly. -/
theorem lipschitzWith_normed_bump_convolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (φ : ContDiffBump (0 : E)) (L : ℝ≥0) (f : E → ℝ) (hf : LipschitzWith L f) :
    LipschitzWith L (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) := by
  have hi (x : E) : Integrable (fun t => φ.normed μ t * f (x-t)) μ := by
    exact φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed hf.continuous.locallyIntegrable x
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  change dist (∫ t, φ.normed μ t * f (x-t) ∂μ) (∫ t, φ.normed μ t * f (y-t) ∂μ) ≤ _
  rw [dist_eq_norm, ← integral_sub (hi x) (hi y)]
  calc
    _ ≤ ∫ t, ‖φ.normed μ t * f (x-t) - φ.normed μ t * f (y-t)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t, φ.normed μ t * ((L : ℝ) * dist x y) ∂μ := by
      apply integral_mono ((hi x).sub (hi y)).norm (φ.integrable_normed.mul_const _)
      intro t
      change ‖φ.normed μ t * f (x-t) - φ.normed μ t * f (y-t)‖ ≤
        φ.normed μ t * ((L : ℝ) * dist x y)
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      simpa only [← dist_eq_norm, dist_sub_right] using hf.dist_le_mul (x-t) (y-t)
    _ = (L : ℝ) * dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- Smooth approximation at every positive scale, retaining the original
Lipschitz constant and a uniform error bounded by L times the scale. -/
theorem exists_contDiff_lipschitzWith_dist_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : ℝ≥0) (f : E → ℝ) (hf : LipschitzWith L f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith L g ∧
      ∀ x, dist (g x) (f x) ≤ (L : ℝ) * ε := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨φ.normed μ ⋆[lsmul ℝ ℝ, μ] f, ?_,
    lipschitzWith_normed_bump_convolution μ φ L f hf, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      φ.contDiff_normed hf.continuous.locallyIntegrable
  · intro x
    apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    intro y hy
    exact (hf.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy.le L.coe_nonneg)

/-- A single smooth sequence, with a quantitative uniform error and exactly the
original Lipschitz constant. The zero-Lipschitz case is included. -/
theorem exists_contDiff_lipschitzWith_sequence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : ℝ≥0) (f : E → ℝ) (hf : LipschitzWith L f) :
    ∃ g : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, LipschitzWith L (g n)) ∧
      (∀ n x, dist (g n x) (f x) ≤ (L : ℝ) * (1 / ((n : ℝ) + 1))) ∧
      TendstoUniformly g f atTop := by
  have hex (n : ℕ) := exists_contDiff_lipschitzWith_dist_le L f hf
    (1 / ((n : ℝ) + 1)) (by positivity)
  choose g hgc hgl hge using hex
  refine ⟨g, hgc, hgl, hge, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (L : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (L : ℝ)
  filter_upwards [ht.eventually (Iio_mem_nhds hε)] with n hn x
  have hx : dist (f x) (g n x) ≤ (L : ℝ) * (1 / ((n : ℝ) + 1)) := by
    simpa only [dist_comm] using hge n x
  exact hx.trans_lt hn

/-- Uniform approximation preserves a centered sub-Gaussian MGF with the same
variance parameter. This uses actual integrable expectations and probability
normalization; no independence or Gaussian-specific regularity is needed. -/
theorem hasSubgaussianMGF_of_uniform_centered_approximation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (g : ℕ → Ω → ℝ) (ε : ℕ → ℝ)
    (hf : Integrable f μ) (hg : ∀ n, Integrable (g n) μ)
    (hε : Tendsto ε atTop (𝓝 0)) (happrox : ∀ n x, dist (g n x) (f x) ≤ ε n)
    (c : ℝ≥0)
    (hsub : ∀ n, HasSubgaussianMGF (fun x => g n x - ∫ y, g n y ∂μ) c μ) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂μ) c μ := by
  have hi (n : ℕ) : ‖(∫ y, f y ∂μ) - ∫ y, g n y ∂μ‖ ≤ ε n := by
    rw [← integral_sub hf (hg n)]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := μ) (ae_of_all μ (fun x => by
        simpa only [← dist_eq_norm, dist_comm] using happrox n x))
  have hc (n : ℕ) (x : Ω) :
      ‖(f x - ∫ y, f y ∂μ) - (g n x - ∫ y, g n y ∂μ)‖ ≤ 2 * ε n := by
    calc
      _ = ‖(f x - g n x) - ((∫ y, f y ∂μ) - ∫ y, g n y ∂μ)‖ := by congr 1; ring
      _ ≤ ‖f x - g n x‖ + ‖(∫ y, f y ∂μ) - ∫ y, g n y ∂μ‖ := norm_sub_le _ _
      _ ≤ ε n + ε n := add_le_add (by
        simpa only [← dist_eq_norm, dist_comm] using happrox n x) (hi n)
      _ = 2 * ε n := by ring
  have he (n : ℕ) (t : ℝ) (x : Ω) :
      Real.exp (t * (f x - ∫ y, f y ∂μ)) ≤
        Real.exp (2 * |t| * ε n) * Real.exp (t * (g n x - ∫ y, g n y ∂μ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh : t * ((f x - ∫ y, f y ∂μ) - (g n x - ∫ y, g n y ∂μ)) ≤
        |t| * (2 * ε n) := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hc n x) (abs_nonneg t)
    linarith
  have hint (t : ℝ) : Integrable (fun x => Real.exp (t * (f x - ∫ y, f y ∂μ))) μ := by
    apply (((hsub 0).integrable_exp_mul t).const_mul (Real.exp (2 * |t| * ε 0))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((hf.aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul t))
    exact ae_of_all μ (fun x => by simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using he 0 t x)
  refine ⟨hint, fun t => ?_⟩
  have hbound (n : ℕ) : mgf (fun x => f x - ∫ y, f y ∂μ) μ t ≤
      Real.exp (2 * |t| * ε n) * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
    calc
      _ ≤ ∫ x, Real.exp (2 * |t| * ε n) *
          Real.exp (t * (g n x - ∫ y, g n y ∂μ)) ∂μ :=
        integral_mono (hint t) (((hsub n).integrable_exp_mul t).const_mul _) (he n t)
      _ = Real.exp (2 * |t| * ε n) * mgf (fun x => g n x - ∫ y, g n y ∂μ) μ t :=
        integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hsub n).mgf_le t) (Real.exp_nonneg _)
  have ht : Tendsto (fun n => Real.exp (2 * |t| * ε n) *
      Real.exp ((c : ℝ) * t ^ 2 / 2)) atTop (𝓝 (Real.exp ((c : ℝ) * t ^ 2 / 2))) := by
    have h := (Real.continuous_exp.continuousAt.tendsto.comp (hε.const_mul (2 * |t|))).mul_const
      (Real.exp ((c : ℝ) * t ^ 2 / 2))
    dsimp only [Function.comp_def] at h
    simpa only [mul_zero, Real.exp_zero, one_mul] using h
  exact ge_of_tendsto ht (Eventually.of_forall hbound)

/-- The C¹ Gaussian concentration theorem suffices for every globally Lipschitz
observable, with the same sharp variance L² and its actual expectation. -/
theorem hasSubgaussianMGF_stdGaussian_of_smooth_bound
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : ℝ≥0) (f : E → ℝ) (hf : LipschitzWith L f)
    (hsmooth : ∀ g : E → ℝ, ContDiff ℝ 1 g → LipschitzWith L g →
      HasSubgaussianMGF (fun x => g x - ∫ y, g y ∂stdGaussian E) (L ^ 2) (stdGaussian E)) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂stdGaussian E) (L ^ 2) (stdGaussian E) := by
  obtain ⟨g, hgc, hgl, hge, _⟩ := exists_contDiff_lipschitzWith_sequence L f hf
  apply hasSubgaussianMGF_of_uniform_centered_approximation (stdGaussian E) f g
    (fun n => (L : ℝ) * (1 / ((n : ℝ) + 1)))
    (integrable_stdGaussian_lipschitz L f hf)
    (fun n => integrable_stdGaussian_lipschitz L (g n) (hgl n))
    (by simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (L : ℝ)) hge (L ^ 2)
  intro n
  exact hsmooth (g n) ((hgc n).of_le (by norm_num)) (hgl n)

end HeatFlow
