module

public import HeatFlow.Arcsine

/-!
A quantitative lower Lebesgue-density bound for the actual interval arcsine law.
This is one elementary input to a possible local proof of the weighted
Bernstein--Markov estimate in arXiv:2608.05185v2, Lemma 6.1. The weighted
estimate and deterministic zero-extremality criterion remain open.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace HeatFlow

/-- On the interval interior the arcsine density is at least `1/(πR)`. -/
theorem arcsineKernel_lower_bound (R : ℝ) (hR : 0 < R) {x : ℝ}
    (hx : x ∈ Ioo (-R) R) : 1 / (Real.pi * R) ≤ arcsineKernel R x := by
  have hsqrt : Real.sqrt (R ^ 2 - x ^ 2) ≤ R :=
    Real.sqrt_le_iff.mpr ⟨hR.le, by nlinarith [sq_nonneg x]⟩
  have hden : 0 < Real.pi * Real.sqrt (R ^ 2 - x ^ 2) := by
    have hp := arcsineKernel_pos R hR hx
    exact one_div_pos.mp hp
  exact one_div_le_one_div_of_le hden (mul_le_mul_of_nonneg_left hsqrt Real.pi_pos.le)

/-- The literal density equals a restricted-volume density without an indicator. -/
theorem arcsineMeasure_eq_restrict_withDensity (R : ℝ) :
    arcsineMeasure R = ((volume : Measure ℝ).restrict (Ioo (-R) R)).withDensity
      (fun x => ENNReal.ofReal (arcsineKernel R x)) := by
  have hden : (fun x : ℝ => if x ∈ Ioo (-R) R then ENNReal.ofReal (arcsineKernel R x) else 0) =
      (Ioo (-R) R).indicator (fun x => ENNReal.ofReal (arcsineKernel R x)) := by
    funext x
    simp [Set.indicator_apply]
  rw [arcsineMeasure, hden, withDensity_indicator measurableSet_Ioo]

/-- A uniform positive multiple of Lebesgue measure on the closed interval is
dominated by the actual arcsine probability. Endpoints contribute zero volume. -/
theorem restrict_volume_le_arcsineMeasure (R : ℝ) (hR : 0 < R) :
    ENNReal.ofReal (1 / (Real.pi * R)) • (volume : Measure ℝ).restrict (Icc (-R) R) ≤
      arcsineMeasure R := by
  rw [← restrict_Ioo_eq_restrict_Icc, arcsineMeasure_eq_restrict_withDensity,
    ← withDensity_const]
  exact withDensity_mono ((ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
    ENNReal.ofReal_le_ofReal (arcsineKernel_lower_bound R hR hx))

/-- Every subinterval has the explicit arcsine mass lower bound supplied by its
Lebesgue length. -/
theorem arcsineMeasure_Icc_lower_bound (R : ℝ) (hR : 0 < R) {a b : ℝ}
    (ha : -R ≤ a) (hb : b ≤ R) :
    ENNReal.ofReal ((b - a) / (Real.pi * R)) ≤ arcsineMeasure R (Icc a b) := by
  have hsub : Icc a b ⊆ Icc (-R) R := fun _ hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hm := restrict_volume_le_arcsineMeasure R hR (Icc a b)
  rw [smul_apply, smul_eq_mul, Measure.restrict_eq_self _ hsub, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)] at hm
  convert hm using 1
  congr 1
  ring

/-- A real-valued version of the interval mass lower bound. -/
theorem arcsineMeasure_real_Icc_lower_bound (R : ℝ) (hR : 0 < R) {a b : ℝ}
    (ha : -R ≤ a) (hb : b ≤ R) (hab : a ≤ b) :
    (b - a) / (Real.pi * R) ≤ (arcsineMeasure R).real (Icc a b) := by
  have := arcsineMeasure_probability R hR
  have hm := ENNReal.toReal_mono (measure_ne_top (arcsineMeasure R) (Icc a b))
    (arcsineMeasure_Icc_lower_bound R hR ha hb)
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (b - a) / (Real.pi * R)),
    measureReal_def] using hm

/-- The same lower mass bound for the embedded interval under the actual complex
arcsine integration measure. -/
theorem complexArcsineMeasure_interval_lower_bound (R : ℝ) (hR : 0 < R) {a b : ℝ}
    (ha : -R ≤ a) (hb : b ≤ R) :
    ENNReal.ofReal ((b - a) / (Real.pi * R)) ≤
      complexArcsineMeasure R (Complex.ofReal '' Icc a b) := by
  rw [complexArcsineMeasure, Measure.map_apply Complex.measurable_ofReal
    (isCompact_Icc.image Complex.continuous_ofReal).measurableSet,
    Set.preimage_image_eq _ Complex.ofReal_injective]
  exact arcsineMeasure_Icc_lower_bound R hR ha hb

end HeatFlow
