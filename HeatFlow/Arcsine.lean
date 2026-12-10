module

public import HeatFlow.Semicircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The explicit interval arcsine probability used in arXiv:2608.05185v2,
Lemma 6.1. The inverse-square-root density is defined only on the open interval;
the two endpoints have zero mass. Probability and support require `0 < R`.
This module does not prove the weighted Bernstein--Markov or extremality input.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HeatFlow

def arcsineKernel (R x : ℝ) : ℝ := 1 / (Real.pi * Real.sqrt (R ^ 2 - x ^ 2))

def arcsinePrimitive (R x : ℝ) : ℝ := Real.arcsin (x / R) / Real.pi

theorem arcsineKernel_nonneg (R x : ℝ) : 0 ≤ arcsineKernel R x := by
  unfold arcsineKernel
  positivity

theorem arcsineKernel_pos (R : ℝ) (_hR : 0 < R) {x : ℝ} (hx : x ∈ Ioo (-R) R) :
    0 < arcsineKernel R x := by
  have hs : 0 < R ^ 2 - x ^ 2 := by
    have hp : 0 < (x + R) * (R - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
    nlinarith
  exact one_div_pos.mpr (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hs))

theorem hasDerivAt_arcsinePrimitive (R : ℝ) (hR : 0 < R) {x : ℝ}
    (hx : x ∈ Ioo (-R) R) : HasDerivAt (arcsinePrimitive R) (arcsineKernel R x) x := by
  have hleft : -1 < x / R := (lt_div_iff₀ hR).mpr (by linarith [hx.1])
  have hright : x / R < 1 := (div_lt_iff₀ hR).mpr (by linarith [hx.2])
  have hs : 0 < R ^ 2 - x ^ 2 := by
    have hp : 0 < (x + R) * (R - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
    nlinarith
  have hsqrt : Real.sqrt (1 - (x / R) ^ 2) = Real.sqrt (R ^ 2 - x ^ 2) / R := by
    have heq : 1 - (x / R) ^ 2 = (R ^ 2 - x ^ 2) / R ^ 2 := by
      field_simp
    rw [heq, Real.sqrt_div hs.le, Real.sqrt_sq hR.le]
  have hd := ((Real.hasDerivAt_arcsin (ne_of_gt hleft) (ne_of_lt hright)).comp x
    ((hasDerivAt_id x).div_const R)).div_const Real.pi
  convert hd using 1
  · rfl
  · unfold arcsineKernel
    rw [hsqrt]
    field_simp [hR.ne', (Real.sqrt_pos.mpr hs).ne', Real.pi_ne_zero]

theorem intervalIntegrable_arcsineKernel (R : ℝ) (hR : 0 < R) :
    IntervalIntegrable (arcsineKernel R) volume (-R) R := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := arcsinePrimitive R)
  · exact (Real.continuous_arcsin.comp (continuous_id.div_const R)).div_const Real.pi |>.continuousOn
  · simp only [min_eq_left (show -R ≤ R by linarith), max_eq_right (show -R ≤ R by linarith)]
    exact fun x hx => hasDerivAt_arcsinePrimitive R hR hx
  · exact fun x _ => arcsineKernel_nonneg R x

theorem integral_arcsineKernel (R : ℝ) (hR : 0 < R) :
    (∫ x in (-R)..R, arcsineKernel R x) = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show -R ≤ R by linarith)
    ((Real.continuous_arcsin.comp (continuous_id.div_const R)).div_const Real.pi).continuousOn
    (fun x hx => hasDerivAt_arcsinePrimitive R hR hx) (intervalIntegrable_arcsineKernel R hR)]
  change Real.arcsin (R / R) / Real.pi - Real.arcsin (-R / R) / Real.pi = 1
  simp only [neg_div, div_self hR.ne', Real.arcsin_one, Real.arcsin_neg_one]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- The paper's explicit arcsine density on the nondegenerate interval `[-R,R]`. -/
def arcsineMeasure (R : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => if x ∈ Ioo (-R) R then ENNReal.ofReal (arcsineKernel R x) else 0)

theorem arcsineMeasure_eq_withDensity (R : ℝ) :
    arcsineMeasure R = volume.withDensity
      (fun x => ENNReal.ofReal ((Ioo (-R) R).indicator (arcsineKernel R) x)) := by
  unfold arcsineMeasure
  apply congrArg (fun f : ℝ → ℝ≥0∞ => volume.withDensity f)
  funext x
  by_cases hx : x ∈ Ioo (-R) R <;> simp [hx]

theorem arcsineMeasure_probability (R : ℝ) (hR : 0 < R) : IsProbabilityMeasure (arcsineMeasure R) where
  measure_univ := by
    have hint : IntegrableOn (arcsineKernel R) (Ioo (-R) R) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (show -R ≤ R by linarith)).mp
        (intervalIntegrable_arcsineKernel R hR)
    rw [arcsineMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hden : (fun x : ℝ => if x ∈ Ioo (-R) R then ENNReal.ofReal (arcsineKernel R x) else 0) =
        (Ioo (-R) R).indicator (fun x => ENNReal.ofReal (arcsineKernel R x)) := by
      funext x
      simp [Set.indicator_apply]
    rw [hden, lintegral_indicator measurableSet_Ioo,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x => arcsineKernel_nonneg R x),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show -R ≤ R by linarith), integral_arcsineKernel R hR,
      ENNReal.ofReal_one]


theorem measurable_arcsineKernel (R : ℝ) : Measurable (arcsineKernel R) := by
  unfold arcsineKernel
  fun_prop

theorem measurable_arcsineDensity (R : ℝ) :
    Measurable (fun x => if x ∈ Ioo (-R) R then ENNReal.ofReal (arcsineKernel R x) else 0) :=
  Measurable.ite measurableSet_Ioo (measurable_arcsineKernel R).ennreal_ofReal measurable_const

theorem support_arcsineMeasure_subset (R : ℝ) : (arcsineMeasure R).support ⊆ Icc (-R) R := by
  apply Measure.support_subset_of_isClosed isClosed_Icc
  change ∀ᵐ x ∂arcsineMeasure R, x ∈ Icc (-R) R
  rw [arcsineMeasure, ae_withDensity_iff (measurable_arcsineDensity R)]
  exact ae_of_all _ fun x hx => by
    by_contra hn
    have hn' : x ∉ Ioo (-R) R := fun hh => hn ⟨hh.1.le, hh.2.le⟩
    exact hx (by simp [hn'])

/-- Exact support of the explicit positive-radius arcsine law. -/
theorem support_arcsineMeasure (R : ℝ) (hR : 0 < R) :
    (arcsineMeasure R).support = Icc (-R) R := by
  apply Set.Subset.antisymm (support_arcsineMeasure_subset R)
  have hpos : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo (-R) R),
      ENNReal.ofReal ((Ioo (-R) R).indicator (arcsineKernel R) x) ≠ 0 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx => by
      rw [Set.indicator_of_mem hx]
      exact (ENNReal.ofReal_pos.mpr (arcsineKernel_pos R hR hx)).ne'
  have hmeas : Measurable (fun x => ENNReal.ofReal ((Ioo (-R) R).indicator (arcsineKernel R) x)) :=
    ((measurable_arcsineKernel R).indicator measurableSet_Ioo).ennreal_ofReal
  have hac : (volume : Measure ℝ).restrict (Ioo (-R) R) ≪
      (arcsineMeasure R).restrict (Ioo (-R) R) := by
    rw [arcsineMeasure_eq_withDensity, restrict_withDensity measurableSet_Ioo]
    exact withDensity_absolutelyContinuous' hmeas.aemeasurable hpos
  have hac' : (volume : Measure ℝ).restrict (Ioo (-R) R) ≪ arcsineMeasure R :=
    hac.trans Measure.restrict_le_self.absolutelyContinuous
  have hIoo : Ioo (-R) R ⊆ (arcsineMeasure R).support := by
    intro x hx
    apply hac'.support_mono
    apply Measure.interior_inter_support
    refine ⟨?_, ?_⟩
    · simpa only [interior_Ioo] using hx
    · rw [Measure.support_eq_univ]
      trivial
  have hclosed := closure_minimal hIoo (arcsineMeasure R).isClosed_support
  rw [closure_Ioo (by linarith : -R ≠ R)] at hclosed
  exact hclosed

theorem isCompact_support_arcsineMeasure (R : ℝ) (hR : 0 < R) :
    IsCompact (arcsineMeasure R).support := by
  rw [support_arcsineMeasure R hR]
  exact isCompact_Icc

/-- The compact real interval embedded in the complex plane. -/
def arcsineInterval (R : ℝ) : Set ℂ := Complex.ofReal '' Icc (-R) R

theorem isCompact_arcsineInterval (R : ℝ) : IsCompact (arcsineInterval R) :=
  isCompact_Icc.image Complex.continuous_ofReal

/-- The paper's arcsine integration measure, viewed as a measure on the complex
plane for polynomial evaluations. -/
def complexArcsineMeasure (R : ℝ) : Measure ℂ := (arcsineMeasure R).map Complex.ofReal

theorem complexArcsineMeasure_probability (R : ℝ) (hR : 0 < R) :
    IsProbabilityMeasure (complexArcsineMeasure R) := by
  exact (Measure.isProbabilityMeasure_map_iff Complex.measurable_ofReal.aemeasurable).mpr
    (arcsineMeasure_probability R hR)

theorem complexArcsineMeasure_compl_interval (R : ℝ) :
    complexArcsineMeasure R (arcsineInterval R)ᶜ = 0 := by
  have hsupp : ∀ᵐ x ∂arcsineMeasure R, x ∈ (arcsineMeasure R).support :=
    (arcsineMeasure R).support_mem_ae
  have hmem : ∀ᵐ x ∂arcsineMeasure R, x ∈ Icc (-R) R :=
    hsupp.mono fun x hx => support_arcsineMeasure_subset R hx
  rw [complexArcsineMeasure, Measure.map_apply Complex.measurable_ofReal
    (isCompact_arcsineInterval R).measurableSet.compl]
  exact ae_iff.mp (hmem.mono fun x hx => ⟨x, hx, rfl⟩)

theorem support_complexArcsineMeasure_subset (R : ℝ) :
    (complexArcsineMeasure R).support ⊆ arcsineInterval R := by
  apply Measure.support_subset_of_isClosed (isCompact_arcsineInterval R).isClosed
  rw [mem_ae_iff]
  exact complexArcsineMeasure_compl_interval R

theorem isCompact_support_complexArcsineMeasure (R : ℝ) :
    IsCompact (complexArcsineMeasure R).support :=
  (isCompact_arcsineInterval R).of_isClosed_subset (complexArcsineMeasure R).isClosed_support
    (support_complexArcsineMeasure_subset R)

/-- The fixed integration interval `[-3,3]` contains the standard semicircle support. -/
theorem semicircle_support_subset_arcsine_three :
    Complex.ofReal '' (semicircleMeasure 1).support ⊆ arcsineInterval 3 := by
  rw [support_semicircleMeasure 1 zero_lt_one]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨x, by norm_num at hx ⊢; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩

end HeatFlow
