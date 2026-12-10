module

public import OV.WeylInterlacingIntegral

/-! # Integrating the reverse interlacing chart in both orders -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

noncomputable def vandermondeNN {N : ℕ} (x : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |(Matrix.vandermonde x).det|

theorem measurable_vandermondeNN (N : ℕ) : Measurable (@vandermondeNN N) := by
  unfold vandermondeNN
  simp_rw [abs_det_vandermonde]
  fun_prop

theorem vandermondeNN_ne_top {N : ℕ} (x : Fin N → ℝ) : vandermondeNN x ≠ ⊤ := ENNReal.ofReal_ne_top

theorem vandermondeNN_pos {N : ℕ} (x : Fin N → ℝ) (hx : StrictAnti x) : 0 < vandermondeNN x :=
  ENNReal.ofReal_pos.mpr (abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective))

theorem measurableSet_jointGaps (N : ℕ) :
    MeasurableSet {p : (Fin N → ℝ) × (Fin (N + 1) → ℝ) | p.1 ∈ rawLowerGaps p.2} := by
  have hx (i : Fin N) : Measurable (fun p : (Fin N → ℝ) × (Fin (N + 1) → ℝ) => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hy (j : Fin (N + 1)) : Measurable (fun p : (Fin N → ℝ) × (Fin (N + 1) → ℝ) => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  change MeasurableSet {p : (Fin N → ℝ) × (Fin (N + 1) → ℝ) |
    ∀ i, p.1 i < p.2 i.castSucc ∧ p.2 i.succ < p.1 i}
  simp only [ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter (fun i : Fin N =>
    (measurableSet_lt (hx i) (hy i.castSucc)).inter
      (measurableSet_lt (hy i.succ) (hx i)))

/-- The interlacing double integral, with the lower Vandermonde integrated out.
The formulation on raw spaces makes collision and ordering boundaries explicit. -/
theorem lintegral_interlacing_switch (N : ℕ)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : Fin N → ℝ, ∫⁻ y : Fin (N + 1) → ℝ,
      (rawLowerGaps y).indicator (fun x => vandermondeNN x * (vandermondeNN y * f y)) x =
      ∫⁻ y in {y : Fin (N + 1) → ℝ | StrictAnti y},
        ENNReal.ofReal (1 / (N.factorial : ℝ)) * (vandermondeNN y ^ 2 * f y) := by
  have hD := measurable_vandermondeNN
  have hjoint : Measurable (fun p : (Fin N → ℝ) × (Fin (N + 1) → ℝ) =>
      (rawLowerGaps p.2).indicator (fun x => vandermondeNN x * (vandermondeNN p.2 * f p.2)) p.1) := by
    exact ((hD N).comp measurable_fst |>.mul (((hD (N + 1)).mul hf).comp measurable_snd)).indicator
      (measurableSet_jointGaps N)
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  rw [← lintegral_indicator (measurableSet_strictAnti (N + 1))]
  apply lintegral_congr
  intro y
  rw [lintegral_indicator (measurableSet_rawLowerGaps y),
    lintegral_mul_const _ (hD N)]
  have he : (∫⁻ x in rawLowerGaps y, vandermondeNN x) =
      ({u : Fin (N + 1) → ℝ | StrictAnti u}).indicator
        (fun u => ENNReal.ofReal (|(Matrix.vandermonde u).det| / (N.factorial : ℝ))) y :=
    lintegral_rawLowerGaps_vandermonde y
  rw [he]
  by_cases hy : StrictAnti y
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    unfold vandermondeNN
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos N : (0 : ℝ) < (N.factorial : ℝ)),
      ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos N : (0 : ℝ) < (N.factorial : ℝ))]
    simp only [ENNReal.ofReal_one, div_eq_mul_inv]
    ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

end OV.Orbital
