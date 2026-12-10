module

public import OV.HermitianScaledInverse

/-! # Exact positive-chamber change of variables x_i -> 2/x_(N-1-i) -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital

def positiveStrictChamber (N : ℕ) : Set (Fin N → ℝ) :=
  {x | StrictAnti x ∧ ∀ i, 0 < x i}

theorem isOpen_positiveStrictChamber (N : ℕ) : IsOpen (positiveStrictChamber N) := by
  have hs : IsOpen {x : Fin N → ℝ | StrictAnti x} := by
    change IsOpen {x : Fin N → ℝ | ∀ i j, i < j → x j < x i}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun j =>
      isOpen_iInter_of_finite (fun _ => isOpen_lt (continuous_apply j) (continuous_apply i))))
  have hp : IsOpen {x : Fin N → ℝ | ∀ i, 0 < x i} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  exact hs.inter hp

theorem scaledReciprocalReverse_mem {N : ℕ} (x : Fin N → ℝ) (hx : x ∈ positiveStrictChamber N) :
    scaledReciprocalReverse x ∈ positiveStrictChamber N :=
  ⟨scaledReciprocalReverse_strictAnti x hx.1 hx.2, fun i => div_pos (by norm_num) (hx.2 i.rev)⟩

theorem scaledReciprocalReverse_image (N : ℕ) :
    scaledReciprocalReverse '' positiveStrictChamber N = positiveStrictChamber N := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact scaledReciprocalReverse_mem y hy
  · intro hx
    exact ⟨scaledReciprocalReverse x, scaledReciprocalReverse_mem x hx, scaledReciprocalReverse_involutive x⟩

noncomputable def scaledReciprocalDerivative {N : ℕ} (x : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := (2 : ℝ) • reciprocalReverseDerivative x

theorem hasFDerivAt_scaledReciprocalReverse {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    HasFDerivAt scaledReciprocalReverse (scaledReciprocalDerivative x) x := by
  change HasFDerivAt (fun y : Fin N → ℝ => fun i => (2 : ℝ) * (y i.rev)⁻¹)
    ((2 : ℝ) • reciprocalReverseDerivative x) x
  exact (hasFDerivAt_reciprocalReverse x hx).const_smul (2 : ℝ)

theorem abs_det_scaledReciprocalDerivative {N : ℕ} (x : Fin N → ℝ) :
    |(scaledReciprocalDerivative x).det| = (2 : ℝ)^N * ∏ i, ((x i)^2)⁻¹ := by
  change |((2 : ℝ) • (reciprocalReverseDerivative x).toLinearMap).det| = _
  rw [LinearMap.det_smul, abs_mul,
    abs_det_reciprocalReverseDerivative]
  simp

/-- Exact coordinate Jacobian, in the paper's scale 2. -/
theorem lintegral_scaledReciprocalReverse (N : ℕ) (g : (Fin N → ℝ) → ℝ≥0∞) :
    ∫⁻ u in positiveStrictChamber N, g u =
      ∫⁻ x in positiveStrictChamber N,
        ENNReal.ofReal ((2 : ℝ)^N * ∏ i, ((x i)^2)⁻¹) * g (scaledReciprocalReverse x) := by
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin N → ℝ))) (isOpen_positiveStrictChamber N).measurableSet
    (fun x hx => (hasFDerivAt_scaledReciprocalReverse x (fun i => (hx.2 i).ne')).hasFDerivWithinAt)
    (Function.Involutive.injective scaledReciprocalReverse_involutive).injOn g
  rw [scaledReciprocalReverse_image] at he
  simpa only [abs_det_scaledReciprocalDerivative] using he

end OV.MatrixModel
