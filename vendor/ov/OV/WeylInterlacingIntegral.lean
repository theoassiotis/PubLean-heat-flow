module

public import OV.WeylBorderConjugation

/-! # The theta=1 lower-row integral in the recursive Weyl formula -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

def rawLowerGaps {N : ℕ} (y : Fin (N + 1) → ℝ) : Set (Fin N → ℝ) :=
  {x | ∀ i, x i < y i.castSucc ∧ y i.succ < x i}

theorem strictAnti_of_rawLowerGaps {N : ℕ} (y : Fin (N + 1) → ℝ)
    (x : Fin N → ℝ) (h : x ∈ rawLowerGaps y) : StrictAnti y :=
  Fin.strictAnti_iff_succ_lt.mpr (fun i => (h i).2.trans (h i).1)

theorem lower_strictAnti_of_rawLowerGaps {N : ℕ} (y : Fin (N + 1) → ℝ)
    (x : Fin N → ℝ) (h : x ∈ rawLowerGaps y) : StrictAnti x := by
  have hy := strictAnti_of_rawLowerGaps y x h
  intro i j hij
  have hm : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
  exact ((h j).1.trans_le (hy.antitone hm)).trans (h i).2

theorem measurableSet_rawLowerGaps {N : ℕ} (y : Fin (N + 1) → ℝ) : MeasurableSet (rawLowerGaps y) := by
  simp only [rawLowerGaps, ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter (fun i => (measurableSet_lt (measurable_pi_apply i) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_pi_apply i)))

theorem measurableSet_strictAnti (N : ℕ) : MeasurableSet {x : Fin N → ℝ | StrictAnti x} := by
  change MeasurableSet {x : Fin N → ℝ | ∀ i j, i < j → x j < x i}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    MeasurableSet.iInter (fun _ => measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))))

theorem lintegral_gap_vandermonde {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    ∫⁻ x in OpenGapCoordinates y, ENNReal.ofReal |(Matrix.vandermonde x).det| =
      ENNReal.ofReal (|(Matrix.vandermonde y.x).det| / (N.factorial : ℝ)) := by
  have hD : 0 < |(Matrix.vandermonde y.x).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hy.injective)
  have hF : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hc : 0 < (N.factorial : ℝ) / |(Matrix.vandermonde y.x).det| := div_pos hF hD
  have hd (x : Fin N → ℝ) : dixonAndersonDensityReal 1 y.x x =
      ((N.factorial : ℝ) / |(Matrix.vandermonde y.x).det|) * |(Matrix.vandermonde x).det| := by
    norm_num [dixonAndersonDensityReal, Real.Gamma_nat_eq_factorial, Real.rpow_neg_one, div_eq_mul_inv]
  have he := dixonAndersonDensity_normalized 1 zero_lt_one y hy
  rw [← open_closed_gap_restrict] at he
  simp_rw [hd, ENNReal.ofReal_mul hc.le] at he
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at he
  calc
    _ = (ENNReal.ofReal ((N.factorial : ℝ) / |(Matrix.vandermonde y.x).det|))⁻¹ *
        (ENNReal.ofReal ((N.factorial : ℝ) / |(Matrix.vandermonde y.x).det|) *
          ∫⁻ x in OpenGapCoordinates y, ENNReal.ofReal |(Matrix.vandermonde x).det|) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by
      rw [he, mul_one, ← ENNReal.ofReal_inv_of_pos hc, inv_div]

/-- Unsorted and colliding top rows contribute zero. This form is convenient
for Tonelli on raw coordinate spaces. -/
theorem lintegral_rawLowerGaps_vandermonde {N : ℕ} (y : Fin (N + 1) → ℝ) :
    ∫⁻ x in rawLowerGaps y, ENNReal.ofReal |(Matrix.vandermonde x).det| =
      ({u : Fin (N + 1) → ℝ | StrictAnti u}).indicator
        (fun u => ENNReal.ofReal (|(Matrix.vandermonde u).det| / (N.factorial : ℝ))) y := by
  by_cases hy : StrictAnti y
  · rw [Set.indicator_of_mem hy]
    exact lintegral_gap_vandermonde (⟨y,hy.antitone⟩ : Tuple (N + 1)) hy
  · rw [Set.indicator_of_notMem hy]
    have he : rawLowerGaps y = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun x hx => hy (strictAnti_of_rawLowerGaps y x hx))
    rw [he, setLIntegral_empty]

end OV.Orbital
