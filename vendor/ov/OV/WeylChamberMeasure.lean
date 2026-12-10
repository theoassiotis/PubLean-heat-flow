module

public import OV.WeylSpectralFormula

/-! # The Weyl formula on the project's existing closed chamber -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital OV.Ensembles

theorem vandermondeNN_sq_eq {N : ℕ} (x : Fin N → ℝ) :
    vandermondeNN x ^ 2 = ENNReal.ofReal (vandermondePower 2 x) := by
  rw [vandermondePower_eq_abs_det_rpow, Real.rpow_two]
  exact (ENNReal.ofReal_pow (abs_nonneg _) 2).symm

theorem vandermondeNN_eq_zero_of_not_strictAnti {N : ℕ} (x : Fin N → ℝ)
    (hx : Antitone x) (hn : ¬ StrictAnti x) : vandermondeNN x = 0 := by
  have hd : (Matrix.vandermonde x).det = 0 := by
    by_contra h
    exact hn (hx.strictAnti_iff_injective.mpr (Matrix.det_vandermonde_ne_zero_iff.mp h))
  simp [vandermondeNN, hd]

theorem lintegral_vandermonde_strict_eq_closed (N : ℕ)
    (g : (Fin N → ℝ) → ℝ≥0∞) :
    ∫⁻ x in {x : Fin N → ℝ | StrictAnti x}, vandermondeNN x ^ 2 * g x =
      ∫⁻ x in {x : Fin N → ℝ | Antitone x}, vandermondeNN x ^ 2 * g x := by
  rw [← lintegral_indicator (measurableSet_strictAnti N),
    ← lintegral_indicator isClosed_antitone.measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : StrictAnti x
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx.antitone]
  · rw [Set.indicator_of_notMem hx]
    by_cases ha : Antitone x
    · rw [Set.indicator_of_mem ha, vandermondeNN_eq_zero_of_not_strictAnti x ha hx, zero_pow (by decide), zero_mul]
    · rw [Set.indicator_of_notMem ha]

/-- The exact Weyl pushforward in the tuple space for the Weyl chamber. -/
theorem hermitianLebesgue_map_eigenvalues (N : ℕ) :
    (hermitianLebesgue N).map eigenvalues =
      weylConstant N • (chamberVolume N).withDensity
        (fun x => ENNReal.ofReal (vandermondePower 2 x.x)) := by
  apply (Tuple.isClosedEmbedding_x N).measurableEmbedding.map_injective
  rw [Measure.map_map Tuple.measurable_x (measurable_eigenvalues N), Measure.map_smul _ Tuple.measurable_x.aemeasurable]
  apply Measure.ext_of_lintegral
  intro f hf
  have hD : Measurable (fun x : Tuple N => ENNReal.ofReal (vandermondePower 2 x.x)) :=
    ((measurable_vandermondePower 2 N).comp Tuple.measurable_x).ennreal_ofReal
  have hfT : Measurable (fun x : Tuple N => f x.x) := hf.comp Tuple.measurable_x
  rw [lintegral_map hf (Tuple.measurable_x.comp (measurable_eigenvalues N)),
    lintegral_smul_measure, lintegral_map hf Tuple.measurable_x,
    lintegral_withDensity_eq_lintegral_mul _ hD hfT]
  simp only [Function.comp_apply, Pi.mul_apply, smul_eq_mul]
  rw [lintegral_hermitianLebesgue_spectrum N f hf, lintegral_vandermonde_strict_eq_closed]
  congr 1
  simp_rw [← vandermondeNN_sq_eq]
  exact (lintegral_chamberVolume_raw N (fun x => vandermondeNN x ^ 2 * f x)).symm

end OV.MatrixModel
