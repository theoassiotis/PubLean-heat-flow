module

public import OV.RankOneModel
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Moments.Variance

/-! # Almost-sure convergence of centered independent finite-variance series

The conclusion is conditional summability in the natural order, as needed by
the centered rank-one series in equation (8).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace OV.Series

def sumsThrough (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ := ∑ k ∈ range (n + 1), X k

theorem martingale_partial {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hsm : ∀ k, StronglyMeasurable (X k)) (hint : ∀ k, Integrable (X k) μ)
    (hind : iIndepFun X μ) (hmean : ∀ k, ∫ s, X k s ∂μ = 0) :
    Martingale (sumsThrough X) (Filtration.natural X hsm) μ := by
  let ℱ := Filtration.natural X hsm
  have hXa := Filtration.stronglyAdapted_natural hsm
  have hSa : StronglyAdapted ℱ (sumsThrough X) := by
    intro n
    apply (range (n + 1)).stronglyMeasurable_sum
    intro k hk
    exact (hXa k).mono (ℱ.mono (by have := mem_range.mp hk; omega))
  have hSi (n : ℕ) : Integrable (sumsThrough X n) μ := by
    exact integrable_finsetSum' (range (n + 1)) (fun k _ => hint k)
  apply martingale_nat hSa hSi
  intro n
  have he : sumsThrough X (n + 1) = sumsThrough X n + X (n + 1) := by
    exact sum_range_succ _ _
  have hfix : μ[sumsThrough X n | ℱ n] = sumsThrough X n :=
    condExp_of_stronglyMeasurable (ℱ.le n) (hSa n) (hSi n)
  have hnew := hind.condExp_natural_ae_eq_of_lt hsm (Nat.lt_succ_self n)
  rw [hmean (n + 1)] at hnew
  have hsum := condExp_add (hSi n) (hint (n + 1)) (m := ℱ n)
  rw [he]
  filter_upwards [hsum, hnew] with s hs hn
  rw [hs, hfix]
  change sumsThrough X n s = sumsThrough X n s + μ[X (n + 1) | ℱ n] s
  have hn' : μ[X (n + 1) | ℱ n] s = 0 := hn
  rw [hn', add_zero]

/-- Square-summable variances imply a.s. natural-order convergence. No
absolute-summability conclusion is asserted. -/
theorem ae_summable_conditional {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hsm : ∀ k, StronglyMeasurable (X k)) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hind : iIndepFun X μ) (hmean : ∀ k, ∫ s, X k s ∂μ = 0)
    (hvar : Summable (fun k => variance (X k) μ)) :
    ∀ᵐ s ∂μ, Summable (fun k => X k s) (SummationFilter.conditional ℕ) := by
  have hint (k : ℕ) : Integrable (X k) μ := (hLp k).integrable (by norm_num)
  have hS (n : ℕ) : MemLp (sumsThrough X n) 2 μ := by
    exact memLp_finsetSum' (range (n + 1)) (fun k _ => hLp k)
  have hSi (n : ℕ) : Integrable (sumsThrough X n) μ := (hS n).integrable (by norm_num)
  have hmeanS (n : ℕ) : ∫ s, sumsThrough X n s ∂μ = 0 := by
    simp only [sumsThrough, Finset.sum_apply]
    rw [integral_finsetSum _ (fun k _ => hint k)]
    simp only [hmean, sum_const_zero]
  have hvariance (n : ℕ) : variance (sumsThrough X n) μ = ∑ k ∈ range (n + 1), variance (X k) μ :=
    IndepFun.variance_sum (fun k _ => hLp k) (fun _ _ _ _ hne => hind.indepFun hne)
  have hsq (n : ℕ) : ∫ s, (sumsThrough X n s) ^ 2 ∂μ ≤ ∑' k, variance (X k) μ := by
    rw [← variance_of_integral_eq_zero (hSi n).aemeasurable (hmeanS n), hvariance]
    exact hvar.sum_le_tsum _ (fun k _ => variance_nonneg _ _)
  have hnorm (n : ℕ) : ∫ s, ‖sumsThrough X n s‖ ∂μ ≤ 1 + ∑' k, variance (X k) μ := by
    calc
      _ ≤ ∫ s, (1 : ℝ) + (sumsThrough X n s) ^ 2 ∂μ := by
        apply integral_mono (hSi n).norm ((integrable_const 1).add (hS n).integrable_sq)
        intro s
        change ‖sumsThrough X n s‖ ≤ 1 + (sumsThrough X n s) ^ 2
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|sumsThrough X n s| - 1), sq_abs (sumsThrough X n s), abs_nonneg (sumsThrough X n s)]
      _ = 1 + ∫ s, (sumsThrough X n s) ^ 2 ∂μ := by
        rw [integral_add (integrable_const 1) (hS n).integrable_sq]
        simp
      _ ≤ _ := by linarith [hsq n]
  have hb (n : ℕ) : eLpNorm (sumsThrough X n) 1 μ ≤ ENNReal.ofReal (1 + ∑' k, variance (X k) μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hSi n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hSi n)]
    exact ENNReal.ofReal_le_ofReal (hnorm n)
  have hmt := martingale_partial μ X hsm hint hind hmean
  have ha := hmt.submartingale.exists_ae_tendsto_of_bdd
    (lt_of_le_of_lt (iSup_le hb) ENNReal.ofReal_lt_top)
  filter_upwards [ha] with s hs
  obtain ⟨c, hc⟩ := hs
  refine ⟨c, ?_⟩
  change Tendsto (fun t : Finset ℕ => ∑ k ∈ t, X k s)
    (SummationFilter.conditional ℕ).filter (𝓝 c)
  rw [SummationFilter.conditional_filter_eq_map_Iic, tendsto_map'_iff]
  have hi (n : ℕ) : Iic n = range (n + 1) := by
    ext k
    simp only [mem_Iic, mem_range]
    omega
  simpa only [Function.comp_def, hi, sumsThrough, Finset.sum_apply] using hc

/-- The uniform-variance form used for Gaussian rank-one entries. -/
theorem ae_summable_weighted {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ha : Summable (fun k => (a k) ^ 2))
    (X : ℕ → Ω → ℝ) (hsm : ∀ k, StronglyMeasurable (X k)) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hind : iIndepFun X μ) (hmean : ∀ k, ∫ s, X k s ∂μ = 0)
    {C : ℝ} (hvar : ∀ k, variance (X k) μ ≤ C) :
    ∀ᵐ s ∂μ, Summable (fun k => a k * X k s) (SummationFilter.conditional ℕ) := by
  let Y : ℕ → Ω → ℝ := fun k s => a k * X k s
  have hYs (k : ℕ) : StronglyMeasurable (Y k) := (hsm k).const_mul _
  have hYp (k : ℕ) : MemLp (Y k) 2 μ := (hLp k).const_mul _
  have hYi : iIndepFun Y μ := by
    simpa only [Y, Function.comp_def] using
      hind.comp (fun k t => a k * t) (fun _ => measurable_const.mul measurable_id)
  have hYm (k : ℕ) : ∫ s, Y k s ∂μ = 0 := by
    simp only [Y, integral_const_mul, hmean, mul_zero]
  have hYv : Summable (fun k => variance (Y k) μ) := by
    apply (ha.mul_right C).of_nonneg_of_le (fun k => variance_nonneg _ _)
    intro k
    change variance (fun s => a k * X k s) μ ≤ (a k) ^ 2 * C
    rw [variance_const_mul]
    exact mul_le_mul_of_nonneg_left (hvar k) (sq_nonneg _)
  exact ae_summable_conditional μ Y hYs hYp hYi hYm hYv

theorem ae_summable_weighted_complex {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℕ → ℝ) (ha : Summable (fun k => (a k) ^ 2))
    (Z : ℕ → Ω → ℂ) (hsm : ∀ k, StronglyMeasurable (Z k)) (hind : iIndepFun Z μ)
    (hLpR : ∀ k, MemLp (fun s => (Z k s).re) 2 μ)
    (hLpI : ∀ k, MemLp (fun s => (Z k s).im) 2 μ)
    (hmeanR : ∀ k, ∫ s, (Z k s).re ∂μ = 0) (hmeanI : ∀ k, ∫ s, (Z k s).im ∂μ = 0)
    {C : ℝ} (hvarR : ∀ k, variance (fun s => (Z k s).re) μ ≤ C)
    (hvarI : ∀ k, variance (fun s => (Z k s).im) μ ≤ C) :
    ∀ᵐ s ∂μ, Summable (fun k => (a k : ℂ) * Z k s) (SummationFilter.conditional ℕ) := by
  have hsmR (k : ℕ) : StronglyMeasurable (fun s => (Z k s).re) :=
    Complex.continuous_re.comp_stronglyMeasurable (hsm k)
  have hsmI (k : ℕ) : StronglyMeasurable (fun s => (Z k s).im) :=
    Complex.continuous_im.comp_stronglyMeasurable (hsm k)
  have hiR : iIndepFun (fun k s => (Z k s).re) μ := by
    simpa only [Function.comp_def] using hind.comp (fun _ => Complex.re)
      (fun _ => Complex.continuous_re.measurable)
  have hiI : iIndepFun (fun k s => (Z k s).im) μ := by
    simpa only [Function.comp_def] using hind.comp (fun _ => Complex.im)
      (fun _ => Complex.continuous_im.measurable)
  have hr := ae_summable_weighted μ a ha _ hsmR hLpR hiR hmeanR hvarR
  have hi := ae_summable_weighted μ a ha _ hsmI hLpI hiI hmeanI hvarI
  filter_upwards [hr, hi] with s hsR hsI
  have hR := Complex.summable_ofReal.mpr hsR
  have hI := (Complex.summable_ofReal.mpr hsI).mul_right Complex.I
  apply (hR.add hI).congr
  intro k
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- A complex second-moment bound supplies both real variance bounds. -/
theorem ae_summable_weighted_complex_of_norm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℕ → ℝ) (ha : Summable (fun k => (a k) ^ 2))
    (Z : ℕ → Ω → ℂ) (hsm : ∀ k, StronglyMeasurable (Z k)) (hind : iIndepFun Z μ)
    (hLp : ∀ k, MemLp (Z k) 2 μ) (hmean : ∀ k, ∫ s, Z k s ∂μ = 0)
    {C : ℝ} (hbound : ∀ k, ∫ s, ‖Z k s‖ ^ 2 ∂μ ≤ C) :
    ∀ᵐ s ∂μ, Summable (fun k => (a k : ℂ) * Z k s) (SummationFilter.conditional ℕ) := by
  have hR (k : ℕ) : ∫ s, (Z k s).re ∂μ = 0 := by
    change ∫ s, RCLike.re (Z k s) ∂μ = 0
    rw [integral_re ((hLp k).integrable (by norm_num)), hmean k]
    rfl
  have hI (k : ℕ) : ∫ s, (Z k s).im ∂μ = 0 := by
    change ∫ s, RCLike.im (Z k s) ∂μ = 0
    rw [integral_im ((hLp k).integrable (by norm_num)), hmean k]
    rfl
  have hi (k : ℕ) : Integrable (fun s => ‖Z k s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hLp k).aestronglyMeasurable).mp (hLp k)
  have hVR (k : ℕ) : variance (fun s => (Z k s).re) μ ≤ C := by
    apply (variance_le_expectation_sq (hLp k).re.aestronglyMeasurable).trans
    apply (integral_mono (hLp k).re.integrable_sq (hi k) _).trans (hbound k)
    intro s
    change (Z k s).re ^ 2 ≤ ‖Z k s‖ ^ 2
    have h := Complex.abs_re_le_norm (Z k s)
    nlinarith [sq_abs (Z k s).re, abs_nonneg (Z k s).re, norm_nonneg (Z k s)]
  have hVI (k : ℕ) : variance (fun s => (Z k s).im) μ ≤ C := by
    apply (variance_le_expectation_sq (hLp k).im.aestronglyMeasurable).trans
    apply (integral_mono (hLp k).im.integrable_sq (hi k) _).trans (hbound k)
    intro s
    change (Z k s).im ^ 2 ≤ ‖Z k s‖ ^ 2
    have h := Complex.abs_im_le_norm (Z k s)
    nlinarith [sq_abs (Z k s).im, abs_nonneg (Z k s).im, norm_nonneg (Z k s)]
  exact ae_summable_weighted_complex μ a ha Z hsm hind (fun k => (hLp k).re)
    (fun k => (hLp k).im) hR hI hVR hVI

end OV.Series
