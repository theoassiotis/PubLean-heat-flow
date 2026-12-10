module

public import OV.FiniteProductDensity

/-! # Finite products of scalar densities over general reference measures -/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace OV

theorem finitePi_withDensity {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (f : ι → α → ℝ)
    (hf : ∀ i, Integrable (f i) (μ i)) (hn : ∀ i x, 0 ≤ f i x) :
    Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (f i x))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  have : ∀ i, IsFiniteMeasure ((μ i).withDensity (fun x => ENNReal.ofReal (f i x))) :=
    fun i => ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hn i))).mp (hf i).hasFiniteIntegral⟩
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi μ s]
  have hi : Integrable (fun x : ι → α => ∏ i, f i (x i))
      (Measure.pi (fun i => (μ i).restrict (s i))) :=
    Integrable.fintype_prod (fun i => (hf i).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => hn i (x i)))),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hf i).restrict (Filter.Eventually.of_forall (hn i))

end OV
