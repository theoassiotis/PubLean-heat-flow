module

public import OV.WeylBorderIntegral

/-! # Diagonalizing the lower block in a spectral border integral -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

theorem conjugate_border {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N)
    (v : Fin N → ℂ) (t : ℝ) :
    conjugate (extendUnitary U) (borderHermitian A v t) =
      borderHermitian (conjugate U A) ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) t := by
  apply Subtype.ext
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [conjugate, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_castSucc]
    | cast j =>
      simp [conjugate, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_castSucc,
        Matrix.mulVec, dotProduct, star_sum, star_mul, mul_comm]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [conjugate, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct]
    | cast j => simp [conjugate, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_castSucc]

theorem lintegral_border_conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian (conjugate U A) v t)).x =
      ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian A v t)).x := by
  have hm : Measurable (fun p : (Fin N → ℂ) × ℝ =>
      f (eigenvalues (borderHermitian (conjugate U A) p.1 p.2)).x) := by
    apply hf.comp
    apply Tuple.measurable_x.comp
    apply (measurable_eigenvalues (N + 1)).comp
    exact (continuous_borderHermitian N).measurable.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable (fun v : Fin N → ℂ => ∫⁻ t : ℝ,
      f (eigenvalues (borderHermitian (conjugate U A) v t)).x) := hm.lintegral_prod_right
  have he := lintegral_map (μ := (volume : Measure (Fin N → ℂ))) hG
    (by fun_prop : Measurable (fun v : Fin N → ℂ => (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ v))
  rw [complexVectorVolume_unitary] at he
  rw [he]
  apply lintegral_congr
  intro v
  apply lintegral_congr
  intro t
  rw [← conjugate_border, eigenvalues_conjugate]

theorem lintegral_border_eq_diagonal {N : ℕ} (A : Hermitian N)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian A v t)).x =
      ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian (diagonal (eigenvalues A)) v t)).x := by
  obtain ⟨U, hU⟩ := (eigenvalues_eq_iff_conjugate (diagonal (eigenvalues A)) A).mp (eigenvalues_diagonal _)
  rw [← hU, lintegral_border_conjugate U _ f hf]
  simp only [eigenvalues_conjugate, eigenvalues_diagonal]

end OV.MatrixModel
