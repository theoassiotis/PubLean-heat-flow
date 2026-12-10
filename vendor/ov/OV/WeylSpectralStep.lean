module

public import OV.WeylTonelli

/-! # The induction step for entry-normalized Weyl integration -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital

noncomputable def rawDiagonal {N : ℕ} (x : Fin N → ℝ) : Hermitian N :=
  ⟨Matrix.diagonal (fun i => (x i : ℂ)), Matrix.isHermitian_diagonal_iff.mpr
    (fun _ => by simp [IsSelfAdjoint])⟩

theorem rawDiagonal_tuple {N : ℕ} (x : Tuple N) : rawDiagonal x.x = diagonal x := rfl

theorem continuous_rawDiagonal (N : ℕ) : Continuous (@rawDiagonal N) := by
  apply Continuous.subtype_mk
  exact (continuous_pi (fun i => Complex.continuous_ofReal.comp (continuous_apply i))).matrix_diagonal

noncomputable def spectralBorderIntegral {N : ℕ}
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (x : Fin N → ℝ) : ℝ≥0∞ :=
  ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian (rawDiagonal x) v t)).x

theorem measurable_spectralBorderIntegral {N : ℕ}
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (spectralBorderIntegral f) := by
  have hp : Measurable (fun p : (Fin N → ℝ) × ((Fin N → ℂ) × ℝ) =>
      f (eigenvalues (borderHermitian (rawDiagonal p.1) p.2.1 p.2.2)).x) :=
    hf.comp (Tuple.measurable_x.comp ((measurable_eigenvalues (N + 1)).comp
      ((continuous_borderHermitian N).measurable.comp
        (((continuous_rawDiagonal N).measurable.comp measurable_fst).prodMk measurable_snd))))
  have h : Measurable (fun x : Fin N → ℝ =>
      ∫⁻ p : (Fin N → ℂ) × ℝ, f (eigenvalues (borderHermitian (rawDiagonal x) p.1 p.2)).x) := hp.lintegral_prod_right
  have he (x : Fin N → ℝ) :
      (∫⁻ p : (Fin N → ℂ) × ℝ, f (eigenvalues (borderHermitian (rawDiagonal x) p.1 p.2)).x) =
        spectralBorderIntegral f x := lintegral_prod _ (hp.comp measurable_prodMk_left).aemeasurable
  simpa only [he] using h

theorem vandermondeNN_square_mul_ratio {N : ℕ} (x : Fin N → ℝ) (hx : StrictAnti x)
    (y : Fin (N + 1) → ℝ) (b : ℝ≥0∞) :
    vandermondeNN x ^ 2 *
      (ENNReal.ofReal (|(Matrix.vandermonde y).det| / |(Matrix.vandermonde x).det|) * b) =
        vandermondeNN x * (vandermondeNN y * b) := by
  have hx0 : 0 < |(Matrix.vandermonde x).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective)
  rw [ENNReal.ofReal_div_of_pos hx0, div_eq_mul_inv]
  change vandermondeNN x ^ 2 * (vandermondeNN y * (vandermondeNN x)⁻¹ * b) = _
  calc
    _ = ((vandermondeNN x)⁻¹ * vandermondeNN x) * (vandermondeNN x * (vandermondeNN y * b)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel (vandermondeNN_pos x hx).ne' (vandermondeNN_ne_top x), one_mul]

theorem spectralBorderIntegral_weighted {N : ℕ}
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) (x : Fin N → ℝ) :
    ({x : Fin N → ℝ | StrictAnti x}).indicator
      (fun x => vandermondeNN x ^ 2 * spectralBorderIntegral f x) x =
      (ENNReal.ofReal Real.pi)^N * ∫⁻ y : Fin (N + 1) → ℝ,
        (rawLowerGaps y).indicator (fun x => vandermondeNN x * (vandermondeNN y * f y)) x := by
  by_cases hx : StrictAnti x
  · rw [Set.indicator_of_mem hx]
    let xt : Tuple N := ⟨x, hx.antitone⟩
    have he := lintegral_border_diagonal xt hx f hf
    change spectralBorderIntegral f x = _ at he
    rw [he, ← mul_assoc, mul_comm (vandermondeNN x ^ 2), mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (vandermondeNN_ne_top x))]
    rw [← lintegral_indicator (isOpen_upperGapCoordinates xt).measurableSet]
    apply lintegral_congr
    intro y
    by_cases hg : x ∈ rawLowerGaps y
    · have hu : y ∈ UpperGapCoordinates xt := hg
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem hu]
      exact vandermondeNN_square_mul_ratio x hx y (f y)
    · have hu : y ∉ UpperGapCoordinates xt := hg
      simp only [Set.indicator_of_notMem hg, Set.indicator_of_notMem hu]
  · rw [Set.indicator_of_notMem hx]
    have he (y : Fin (N + 1) → ℝ) : x ∉ rawLowerGaps y :=
      fun h => hx (lower_strictAnti_of_rawLowerGaps y x h)
    simp only [Set.indicator_of_notMem (he _), lintegral_zero, mul_zero]

theorem lintegral_spectralBorderIntegral (N : ℕ)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in {x : Fin N → ℝ | StrictAnti x}, vandermondeNN x ^ 2 * spectralBorderIntegral f x =
      ((ENNReal.ofReal Real.pi)^N * ENNReal.ofReal (1 / (N.factorial : ℝ))) *
        ∫⁻ y in {y : Fin (N + 1) → ℝ | StrictAnti y}, vandermondeNN y ^ 2 * f y := by
  rw [← lintegral_indicator (measurableSet_strictAnti N)]
  simp_rw [spectralBorderIntegral_weighted f hf]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    lintegral_interlacing_switch N f hf,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]

end OV.MatrixModel
