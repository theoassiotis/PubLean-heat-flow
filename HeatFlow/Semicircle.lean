module

public import HeatFlow.Definitions
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalization, support, and density of the exact semicircle measure in the
definitions. Probability claims use positive variance; at zero variance
the density defines the zero measure. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace HeatFlow

/-- The real Lebesgue density occurring in the semicircle formula. -/
def semicircleDensity (s x : ℝ) : ℝ := Real.sqrt (4 * s - x ^ 2) / (2 * Real.pi * s)

theorem continuous_semicircleDensity (s : ℝ) : Continuous (semicircleDensity s) := by
  unfold semicircleDensity
  fun_prop

theorem semicircleDensity_nonneg (s : ℝ) (hs : 0 < s) (x : ℝ) :
    0 ≤ semicircleDensity s x := by
  unfold semicircleDensity
  positivity

theorem semicircleDensity_eq_zero_of_notMem (s : ℝ) (hs : 0 < s) (x : ℝ)
    (hx : x ∉ Icc (-2 * Real.sqrt s) (2 * Real.sqrt s)) : semicircleDensity s x = 0 := by
  have hr := Real.sq_sqrt hs.le
  have hneg : 4 * s - x ^ 2 ≤ 0 := by
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx <;> nlinarith [Real.sqrt_nonneg s]
  simp [semicircleDensity, Real.sqrt_eq_zero_of_nonpos hneg]

/-- The cutoff in the definition is redundant because the square root
vanishes outside the closed support interval. -/
theorem semicircleMeasure_eq_withDensity (s : ℝ) (hs : 0 < s) :
    semicircleMeasure s = volume.withDensity (fun x => ENNReal.ofReal (semicircleDensity s x)) := by
  unfold semicircleMeasure
  congr 1
  funext x
  by_cases hx : x ∈ Icc (-2 * Real.sqrt s) (2 * Real.sqrt s)
  · simp only [hx, ↓reduceIte, semicircleDensity]
  · simp only [hx, ↓reduceIte, semicircleDensity_eq_zero_of_notMem s hs x hx, ENNReal.ofReal_zero]

theorem semicircleDensity_le (s : ℝ) (hs : 0 < s) (x : ℝ) :
    semicircleDensity s x ≤ 1 / (Real.pi * Real.sqrt s) := by
  have hden : 0 < 2 * Real.pi * s := by positivity
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hroot : Real.sqrt (4 * s - x ^ 2) ≤ 2 * Real.sqrt s := by
    calc
      _ ≤ Real.sqrt ((2 * Real.sqrt s) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [Real.sq_sqrt hs.le, sq_nonneg x]
      _ = 2 * Real.sqrt s := Real.sqrt_sq (by positivity)
  have heq : (2 * Real.sqrt s) / (2 * Real.pi * s) = 1 / (Real.pi * Real.sqrt s) := by
    field_simp
    nlinarith [Real.sq_sqrt hs.le]
  exact (div_le_div_of_nonneg_right hroot hden.le).trans_eq heq

/-- Exact normalization of the unscaled square-root profile. -/
theorem integral_semicircle_sqrt (s : ℝ) (hs : 0 < s) :
    (∫ x in (-2 * Real.sqrt s)..(2 * Real.sqrt s), Real.sqrt (4 * s - x ^ 2)) =
      2 * Real.pi * s := by
  let r := 2 * Real.sqrt s
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r ^ 2 = 4 * s := by dsimp [r]; nlinarith [Real.sq_sqrt hs.le]
  have hcomp (x : ℝ) : Real.sqrt (4 * s - (r * x) ^ 2) =
      r * Real.sqrt (1 - x ^ 2) := by
    rw [show 4 * s - (r * x) ^ 2 = r ^ 2 * (1 - x ^ 2) by rw [← hr2]; ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (a := (-1 : ℝ)) (b := 1) (fun x => Real.sqrt (4 * s - x ^ 2)) r
  simp only [hcomp, intervalIntegral.integral_const_mul, smul_eq_mul,
    mul_neg_one, mul_one, integral_sqrt_one_sub_sq] at hscale
  rw [show -2 * Real.sqrt s = -r by dsimp [r]; ring]
  change (∫ x in -r..r, Real.sqrt (4 * s - x ^ 2)) = _
  calc
    _ = r * (r * (Real.pi / 2)) := hscale.symm
    _ = r ^ 2 * (Real.pi / 2) := by ring
    _ = 2 * Real.pi * s := by rw [hr2]; ring

/-- The real density integrates to one over its closed support interval. -/
theorem integral_semicircleDensity_Icc (s : ℝ) (hs : 0 < s) :
    (∫ x in Icc (-2 * Real.sqrt s) (2 * Real.sqrt s), semicircleDensity s x) = 1 := by
  unfold semicircleDensity
  rw [integral_div, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith [Real.sqrt_nonneg s]),
    integral_semicircle_sqrt s hs]
  exact div_self (by positivity)

/-- The exact density has total mass one for positive variance. -/
theorem semicircleMeasure_probability (s : ℝ) (hs : 0 < s) :
    IsProbabilityMeasure (semicircleMeasure s) where
  measure_univ := by
    rw [semicircleMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hf : (fun x : ℝ => if x ∈ Icc (-2 * Real.sqrt s) (2 * Real.sqrt s)
        then ENNReal.ofReal (Real.sqrt (4 * s - x ^ 2) / (2 * Real.pi * s)) else 0) =
        (Icc (-2 * Real.sqrt s) (2 * Real.sqrt s)).indicator
          (fun x => ENNReal.ofReal (semicircleDensity s x)) := by
      funext x
      simp only [Set.indicator_apply, semicircleDensity]
    rw [hf, lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal
        (continuous_semicircleDensity s).continuousOn.integrableOn_Icc
        (ae_of_all _ fun x => semicircleDensity_nonneg s hs x),
      integral_semicircleDensity_Icc s hs, ENNReal.ofReal_one]

instance semicircleMeasure_one_probability : IsProbabilityMeasure (semicircleMeasure 1) :=
  semicircleMeasure_probability 1 zero_lt_one

/-- At zero variance the formula gives the zero measure. -/
@[simp] theorem semicircleMeasure_zero : semicircleMeasure 0 = 0 := by
  simp [semicircleMeasure]

/-- The semicircle measure has a Lebesgue density bounded by `1 / (π sqrt s)`. -/
theorem semicircleMeasure_le_smul_volume (s : ℝ) (hs : 0 < s) :
    semicircleMeasure s ≤ ENNReal.ofReal (1 / (Real.pi * Real.sqrt s)) • (volume : Measure ℝ) := by
  rw [semicircleMeasure_eq_withDensity s hs, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x =>
    ENNReal.ofReal_le_ofReal (semicircleDensity_le s hs x))

/-- The density is strictly positive at every point in the open support interval. -/
theorem semicircleDensity_pos (s : ℝ) (hs : 0 < s) (x : ℝ)
    (hx : x ∈ Ioo (-2 * Real.sqrt s) (2 * Real.sqrt s)) : 0 < semicircleDensity s x := by
  have hprod : 0 < (x + 2 * Real.sqrt s) * (2 * Real.sqrt s - x) :=
    mul_pos (by linarith [hx.1]) (by linarith [hx.2])
  have hdisc : 0 < 4 * s - x ^ 2 := by nlinarith [Real.sq_sqrt hs.le]
  exact div_pos (Real.sqrt_pos.2 hdisc) (by positivity)

theorem support_semicircleMeasure_subset (s : ℝ) (hs : 0 < s) :
    (semicircleMeasure s).support ⊆ Icc (-2 * Real.sqrt s) (2 * Real.sqrt s) := by
  apply Measure.support_subset_of_isClosed isClosed_Icc
  change ∀ᵐ x ∂semicircleMeasure s, x ∈ Icc (-2 * Real.sqrt s) (2 * Real.sqrt s)
  rw [semicircleMeasure_eq_withDensity s hs,
    ae_withDensity_iff (continuous_semicircleDensity s).measurable.ennreal_ofReal]
  exact ae_of_all _ fun x hx => by
    by_contra hn
    exact hx (by rw [semicircleDensity_eq_zero_of_notMem s hs x hn, ENNReal.ofReal_zero])

/-- The support is exactly the closed semicircle interval, including both endpoints. -/
theorem support_semicircleMeasure (s : ℝ) (hs : 0 < s) :
    (semicircleMeasure s).support = Icc (-2 * Real.sqrt s) (2 * Real.sqrt s) := by
  apply Set.Subset.antisymm (support_semicircleMeasure_subset s hs)
  have hpos : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo (-2 * Real.sqrt s) (2 * Real.sqrt s)),
      ENNReal.ofReal (semicircleDensity s x) ≠ 0 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
      (ENNReal.ofReal_pos.mpr (semicircleDensity_pos s hs x hx)).ne'
  have hac : (volume : Measure ℝ).restrict (Ioo (-2 * Real.sqrt s) (2 * Real.sqrt s)) ≪
      (semicircleMeasure s).restrict (Ioo (-2 * Real.sqrt s) (2 * Real.sqrt s)) := by
    rw [semicircleMeasure_eq_withDensity s hs, restrict_withDensity measurableSet_Ioo]
    exact withDensity_absolutelyContinuous'
      (continuous_semicircleDensity s).measurable.ennreal_ofReal.aemeasurable hpos
  have hac' : (volume : Measure ℝ).restrict (Ioo (-2 * Real.sqrt s) (2 * Real.sqrt s)) ≪
      semicircleMeasure s :=
    hac.trans Measure.restrict_le_self.absolutelyContinuous
  have hIoo : Ioo (-2 * Real.sqrt s) (2 * Real.sqrt s) ⊆ (semicircleMeasure s).support := by
    intro x hx
    apply hac'.support_mono
    apply Measure.interior_inter_support
    refine ⟨?_, ?_⟩
    · simpa only [interior_Ioo] using hx
    · rw [Measure.support_eq_univ]
      trivial
  have hclosed := closure_minimal hIoo (semicircleMeasure s).isClosed_support
  rw [closure_Ioo (by nlinarith [Real.sqrt_pos.2 hs] : -2 * Real.sqrt s ≠ 2 * Real.sqrt s)] at hclosed
  exact hclosed

/-- All polynomial moments are integrable because the measure is finite and compactly supported. -/
theorem integrable_pow_semicircleMeasure (s : ℝ) (hs : 0 < s) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (semicircleMeasure s) := by
  have : IsProbabilityMeasure (semicircleMeasure s) := semicircleMeasure_probability s hs
  have hsupp : ∀ᵐ x ∂semicircleMeasure s, x ∈ (semicircleMeasure s).support :=
    (semicircleMeasure s).support_mem_ae
  have hmem : ∀ᵐ x ∂semicircleMeasure s, x ∈ Icc (-2 * Real.sqrt s) (2 * Real.sqrt s) :=
    hsupp.mono fun x hx => support_semicircleMeasure_subset s hs hx
  rw [← Measure.restrict_eq_self_of_ae_mem hmem]
  exact (continuous_id.pow k).integrableOn_Icc

/-- Integrating against the measure is the normalized square-root interval integral. -/
theorem integral_semicircleMeasure (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ x, f x ∂semicircleMeasure s) =
      (∫ x in Icc (-2 * Real.sqrt s) (2 * Real.sqrt s),
        f x * Real.sqrt (4 * s - x ^ 2)) / (2 * Real.pi * s) := by
  rw [semicircleMeasure_eq_withDensity s hs,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_semicircleDensity s).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal (semicircleDensity_nonneg s hs _), smul_eq_mul]
  have hf : (fun x => semicircleDensity s x * f x) =
      (Icc (-2 * Real.sqrt s) (2 * Real.sqrt s)).indicator
        (fun x => f x * Real.sqrt (4 * s - x ^ 2) / (2 * Real.pi * s)) := by
    funext x
    by_cases hx : x ∈ Icc (-2 * Real.sqrt s) (2 * Real.sqrt s)
    · rw [Set.indicator_of_mem hx]
      unfold semicircleDensity
      ring
    · rw [Set.indicator_of_notMem hx, semicircleDensity_eq_zero_of_notMem s hs x hx, zero_mul]
  rw [hf, integral_indicator measurableSet_Icc, integral_div]

/-- The exact semicircle measure is centered. -/
theorem integral_id_semicircleMeasure (s : ℝ) (hs : 0 < s) :
    (∫ x : ℝ, x ∂semicircleMeasure s) = 0 := by
  rw [integral_semicircleMeasure s hs, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith [Real.sqrt_nonneg s])]
  have hodd : (∫ x in -(2 * Real.sqrt s)..(2 * Real.sqrt s),
      x * Real.sqrt (4 * s - x ^ 2)) = 0 := by
    have hh := intervalIntegral.integral_comp_neg
      (a := -(2 * Real.sqrt s)) (b := 2 * Real.sqrt s)
      (fun x => x * Real.sqrt (4 * s - x ^ 2))
    simp only [neg_sq, neg_mul, intervalIntegral.integral_neg, neg_neg] at hh
    linarith
  rw [show -2 * Real.sqrt s = -(2 * Real.sqrt s) by ring, hodd, zero_div]

/-- The normalized unit-radius quadratic square-root integral. -/
theorem integral_sq_mul_sqrt_one_sub_sq :
    (∫ x in (-1 : ℝ)..1, x ^ 2 * Real.sqrt (1 - x ^ 2)) = Real.pi / 8 := by
  calc
    _ = ∫ x in Real.sin (-(Real.pi / 2))..Real.sin (Real.pi / 2),
        x ^ 2 * Real.sqrt (1 - x ^ 2) := by rw [Real.sin_neg, Real.sin_pi_div_two]
    _ = ∫ x in (-(Real.pi / 2))..(Real.pi / 2),
        Real.sin x ^ 2 * Real.sqrt (1 - Real.sin x ^ 2) * Real.cos x :=
      (intervalIntegral.integral_comp_mul_deriv (fun x _ => Real.hasDerivAt_sin x)
        Real.continuousOn_cos (by fun_prop)).symm
    _ = ∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.sin x ^ 2 * Real.cos x ^ 2 := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le (neg_le_self (le_of_lt (half_pos Real.pi_pos))), Set.mem_Ioc] at hx
      rw [← Real.cos_eq_sqrt_one_sub_sin_sq (le_of_lt hx.1) hx.2]
      ring
    _ = Real.pi / 8 := by
      rw [integral_sin_sq_mul_cos_sq,
        show 4 * (Real.pi / 2) = 2 * Real.pi by ring,
        show 4 * (-(Real.pi / 2)) = -(2 * Real.pi) by ring,
        Real.sin_neg, Real.sin_two_pi]
      ring

/-- Exact second moment of the unnormalized square-root profile. -/
theorem integral_sq_mul_semicircle_sqrt (s : ℝ) (hs : 0 < s) :
    (∫ x in (-2 * Real.sqrt s)..(2 * Real.sqrt s),
      x ^ 2 * Real.sqrt (4 * s - x ^ 2)) = 2 * Real.pi * s ^ 2 := by
  let r := 2 * Real.sqrt s
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r ^ 2 = 4 * s := by dsimp [r]; nlinarith [Real.sq_sqrt hs.le]
  have hcomp (x : ℝ) : (r * x) ^ 2 * Real.sqrt (4 * s - (r * x) ^ 2) =
      r ^ 3 * (x ^ 2 * Real.sqrt (1 - x ^ 2)) := by
    rw [show 4 * s - (r * x) ^ 2 = r ^ 2 * (1 - x ^ 2) by rw [← hr2]; ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    ring
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (a := (-1 : ℝ)) (b := 1) (fun x => x ^ 2 * Real.sqrt (4 * s - x ^ 2)) r
  simp only [hcomp, intervalIntegral.integral_const_mul, smul_eq_mul,
    mul_neg_one, mul_one, integral_sq_mul_sqrt_one_sub_sq] at hscale
  rw [show -2 * Real.sqrt s = -r by dsimp [r]; ring]
  change (∫ x in -r..r, x ^ 2 * Real.sqrt (4 * s - x ^ 2)) = _
  calc
    _ = r * (r ^ 3 * (Real.pi / 8)) := hscale.symm
    _ = (r ^ 2) ^ 2 * (Real.pi / 8) := by ring
    _ = 2 * Real.pi * s ^ 2 := by rw [hr2]; ring

/-- The parameter of the semicircle measure is its variance. -/
theorem integral_sq_semicircleMeasure (s : ℝ) (hs : 0 < s) :
    (∫ x : ℝ, x ^ 2 ∂semicircleMeasure s) = s := by
  rw [integral_semicircleMeasure s hs, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith [Real.sqrt_nonneg s]),
    integral_sq_mul_semicircle_sqrt s hs]
  field_simp

/-- The variance convention in the source agrees with Mathlib's variance. -/
theorem variance_semicircleMeasure (s : ℝ) (hs : 0 < s) :
    ProbabilityTheory.variance (fun x : ℝ => x) (semicircleMeasure s) = s := by
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop)]
  simp only [integral_id_semicircleMeasure s hs, sub_zero]
  exact integral_sq_semicircleMeasure s hs

end HeatFlow
