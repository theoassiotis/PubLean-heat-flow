module

public import OV.ComplexSquaredRadiusVolume

/-! # Finite scalar products and the exact joint radial normalization -/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace OV

theorem sigmaFinite_ennreal_smul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (c : ℝ≥0∞) (hc : c < ∞) : SigmaFinite (c • μ) := by
  refine ⟨⟨⟨spanningSets μ, fun _ => trivial, fun n => ?_, iUnion_spanningSets μ⟩⟩⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top hc (measure_spanningSets_lt_top μ n)

theorem finitePi_const_smul {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (c : ℝ≥0∞) (hc : c < ∞) :
    Measure.pi (fun i => c • μ i) = c ^ Fintype.card ι • Measure.pi μ := by
  let : ∀ i, SigmaFinite (c • μ i) := fun i => sigmaFinite_ennreal_smul (μ i) c hc
  apply Measure.pi_eq
  intro s hs
  rw [smul_apply, Measure.pi_pi]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end OV

namespace OV.MatrixModel

theorem complex_squaredRadii_volume_explicit (N : ℕ) :
    (volume : Measure (Fin N → ℂ)).map (fun v : Fin N → ℂ => fun i => ‖v i‖^2) =
      (ENNReal.ofReal Real.pi)^N • (volume : Measure (Fin N → ℝ)).restrict {r | ∀ i, 0 < r i} := by
  rw [complex_squaredRadii_volume, OV.finitePi_const_smul _ _ ENNReal.ofReal_lt_top]
  have he : Measure.pi (fun _ : Fin N => (volume : Measure ℝ).restrict (Ioi 0)) =
      (volume : Measure (Fin N → ℝ)).restrict {r | ∀ i, 0 < r i} := by
    rw [← Measure.restrict_pi_pi (fun _ : Fin N => (volume : Measure ℝ)) (fun _ => Ioi 0)]
    congr 1
    ext r
    simp
  rw [he, Fintype.card_fin]

end OV.MatrixModel
