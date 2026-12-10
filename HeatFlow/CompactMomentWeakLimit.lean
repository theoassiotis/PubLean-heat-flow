module

public import HeatFlow.CompactRealMomentDetermination
public import HeatFlow.WeakConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Polynomial
open scoped Topology BoundedContinuousFunction

namespace HeatFlow

private theorem integrable_eval_of_pow {μ : Measure ℝ}
    (hi : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) (p : Polynomial ℝ) :
    Integrable p.eval μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [show (p + q).eval = (p.eval + q.eval) by funext x; exact eval_add]
      exact hp.add hq
  | monomial k a => simpa only [eval_monomial] using (hi k).const_mul a

private theorem tendsto_integral_eval_of_pow {ι : Type*} {l : Filter ι}
    {ν : ι → Measure ℝ} {μ : Measure ℝ}
    (hi : ∀ i k, Integrable (fun x : ℝ => x ^ k) (ν i))
    (hμi : ∀ k, Integrable (fun x : ℝ => x ^ k) μ)
    (ht : ∀ k : ℕ, Tendsto (fun i => ∫ x, x ^ k ∂ν i) l (𝓝 (∫ x, x ^ k ∂μ)))
    (p : Polynomial ℝ) :
    Tendsto (fun i => ∫ x, p.eval x ∂ν i) l (𝓝 (∫ x, p.eval x ∂μ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [eval_add]
      have hν (i : ι) := integral_add (integrable_eval_of_pow (hi i) p)
        (integrable_eval_of_pow (hi i) q)
      have hμ := integral_add (integrable_eval_of_pow hμi p) (integrable_eval_of_pow hμi q)
      simp_rw [hν, hμ]
      exact hp.add hq
  | monomial k a =>
      simp only [eval_monomial, integral_const_mul]
      exact (ht k).const_mul a

private def coeffAbsSum (p : Polynomial ℝ) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|

private theorem coeffAbsSum_nonneg (p : Polynomial ℝ) : 0 ≤ coeffAbsSum p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem abs_eval_le_coeffAbsSum_mul_pow (p : Polynomial ℝ) {x : ℝ} (hx : 1 ≤ |x|) :
    |p.eval x| ≤ coeffAbsSum p * |x| ^ p.natDegree := by
  rw [eval_eq_sum_range, coeffAbsSum, Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i * x ^ i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_pow]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact pow_le_pow_right₀ hx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Ordinary moment convergence to a compactly supported probability implies
weak convergence, allowing unbounded supports for the approximating measures. -/
theorem weakly_of_pow_moments_of_compact_support {ι : Type*} (l : Filter ι)
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (hi : ∀ i (k : ℕ), Integrable (fun x : ℝ => x ^ k) (ν i))
    (ht : ∀ k : ℕ, Tendsto (fun i => ∫ x, x ^ k ∂ν i) l (𝓝 (∫ x, x ^ k ∂μ))) :
    Weakly l ν μ := by
  obtain ⟨M, hM⟩ := hμ.isBounded.subset_closedBall (0 : ℝ)
  let S := max M 1
  let R := 2 * S
  have hS : 1 ≤ S := le_max_right _ _
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  have hSupp : ∀ᵐ x ∂μ, |x| ≤ S := hsupp.mono fun x hx => by
    have hh := hM hx
    change dist x 0 ≤ M at hh
    rw [Real.dist_eq, sub_zero] at hh
    exact hh.trans (le_max_left _ _)
  have hμi (k : ℕ) : Integrable (fun x : ℝ => x ^ k) μ := by
    apply (integrable_const (S ^ k)).mono' (by fun_prop)
    filter_upwards [hSupp] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx k
  intro f
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (norm_nonneg _), ?_⟩
  intro ε hε
  let τ := ε / 4
  have hτ : 0 < τ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f
    f.continuous.continuousOn τ hτ
  let C := (coeffAbsSum p + ‖f‖) * R ^ p.natDegree
  have hC : 0 ≤ C :=
    mul_nonneg (add_nonneg (coeffAbsSum_nonneg p) (norm_nonneg _)) (by positivity)
  have hpowlim : Tendsto (fun m : ℕ => C * (1/2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num)).const_mul C
  obtain ⟨j, hj⟩ := eventually_atTop.1 (hpowlim.eventually (gt_mem_nhds hτ))
  let k := 2 * (j + p.natDegree)
  have hjk : j ≤ k := by dsimp [k]; omega
  have hdk : p.natDegree ≤ k := by dsimp [k]; omega
  have hk : C * (1/2 : ℝ) ^ k < τ := hj k hjk
  let D := C / R ^ k
  have hD : 0 ≤ D := div_nonneg hC (by positivity)
  have hμD : D * (∫ x, x ^ k ∂μ) < τ := by
    have hM : (∫ x, x ^ k ∂μ) ≤ S ^ k := by
      rw [← show (∫ _ : ℝ, S ^ k ∂μ) = S ^ k by simp]
      apply integral_mono_ae (hμi k) (integrable_const _)
      filter_upwards [hSupp] with x hx
      calc
        _ ≤ |x ^ k| := le_abs_self _
        _ = |x| ^ k := abs_pow _ _
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hx k
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hM hD)
    have heq : D * S ^ k = C * (1/2 : ℝ) ^ k := by
      dsimp only [D]
      rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
      congr 2
      dsimp [R]
      field_simp
    rwa [heq]
  have htail : ∀ᶠ i in l, D * (∫ x, x ^ k ∂ν i) < τ :=
    ((ht k).const_mul D).eventually (gt_mem_nhds hμD)
  have hpnear (x : ℝ) (hx : |x| ≤ R) : |f x - p.eval x| ≤ τ := by
    rw [abs_sub_comm]
    exact (hp x (abs_le.mp hx)).le
  have hpμ : |(∫ x, p.eval x ∂μ) - (∫ x, f x ∂μ)| ≤ τ := by
    rw [abs_sub_comm, ← integral_sub (f.integrable (μ := μ)) (integrable_eval_of_pow hμi p)]
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := τ)
      (hSupp.mono fun x hx => by
        rw [Real.norm_eq_abs]
        apply hpnear x (hx.trans _)
        dsimp [R]
        linarith)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
  have hpoint (x : ℝ) : |f x - p.eval x| ≤ τ + D * x ^ k := by
    have hnon : 0 ≤ x ^ k := by dsimp [k]; rw [pow_mul]; positivity
    by_cases hx : |x| ≤ R
    · exact (hpnear x hx).trans (le_add_of_nonneg_right (mul_nonneg hD hnon))
    · have hxR : R ≤ |x| := (lt_of_not_ge hx).le
      have hxa : 1 ≤ |x| := hR.trans hxR
      have hxabs : |x| ^ k = x ^ k := by
        rw [← abs_pow, abs_of_nonneg hnon]
      have hle : |x| ^ p.natDegree ≤ R ^ p.natDegree * (|x| / R) ^ k := by
        conv_lhs =>
          rw [← show R * (|x| / R) = |x| by field_simp, mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_right₀ ((one_le_div hR0).2 hxR) hdk
      calc
        _ ≤ ‖f‖ + coeffAbsSum p * |x| ^ p.natDegree := by
          have h₁ := (f.norm_coe_le_norm x)
          rw [Real.norm_eq_abs] at h₁
          have h₂ := abs_sub_le (f x) 0 (p.eval x)
          rw [sub_zero, zero_sub, abs_neg] at h₂
          exact h₂.trans (add_le_add h₁ (abs_eval_le_coeffAbsSum_mul_pow p hxa))
        _ ≤ (coeffAbsSum p + ‖f‖) * |x| ^ p.natDegree := by
          rw [add_mul, add_comm (coeffAbsSum p * _)]
          exact add_le_add (le_mul_of_one_le_right (norm_nonneg f)
            (one_le_pow₀ hxa)) le_rfl
        _ ≤ D * x ^ k := by
          have hle' := mul_le_mul_of_nonneg_left hle
            (add_nonneg (coeffAbsSum_nonneg p) (norm_nonneg f))
          convert hle' using 1
          rw [div_pow, hxabs]
          simp only [D, C]
          ring
        _ ≤ _ := le_add_of_nonneg_left hτ.le
  have hclose := (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_integral_eval_of_pow hi hμi ht p)).eventually (gt_mem_nhds hτ)
  filter_upwards [htail, hclose] with i hit hic
  have hip : |(∫ x, f x ∂ν i) - (∫ x, p.eval x ∂ν i)| < 2 * τ := by
    rw [← integral_sub (f.integrable (μ := ν i)) (integrable_eval_of_pow (hi i) p)]
    have hb := integral_mono
      (((f.integrable (μ := ν i)).sub (integrable_eval_of_pow (hi i) p)).abs)
      ((integrable_const τ).add ((hi i k).const_mul D)) hpoint
    change (∫ x, |f x - p.eval x| ∂ν i) ≤ ∫ x, τ + D * x ^ k ∂ν i at hb
    rw [integral_add (integrable_const τ) ((hi i k).const_mul D),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hb
    exact (abs_integral_le_integral_abs).trans_lt (hb.trans_lt (by linarith))
  rw [Real.norm_eq_abs] at hic ⊢
  let a := ∫ x, f x ∂ν i
  let b := ∫ x, p.eval x ∂ν i
  let c := ∫ x, p.eval x ∂μ
  let d := ∫ x, f x ∂μ
  change |a - d| < ε
  calc
    |a - d| ≤ |a - b| + |b - c| + |c - d| := by
      rw [show a - d = (a - b + (b - c)) + (c - d) by ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < 4 * τ := by linarith
    _ = ε := by dsimp [τ]; ring

end HeatFlow
