module

public import OV.HermitianGaussianDensity

/-! # Unitary invariance of the actual independent-entry Lebesgue measure

The positive finite GUE density is an invariant function of trace(A^2).
Undoing that density transfers GUE invariance to the
specified Lebesgue reference measure, without choosing an abstract Haar scale.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OV.MatrixModel

noncomputable def conjugationMeasurableEquiv {N : ℕ} (U : UnitaryMatrix N) : Hermitian N ≃ᵐ Hermitian N where
  toFun := conjugate U
  invFun := conjugate (star U)
  left_inv A := by rw [← conjugate_mul]; simp
  right_inv A := by rw [← conjugate_mul]; simp
  measurable_toFun := ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  measurable_invFun := ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable

theorem hermitianGaussianPDF_conjugate {N : ℕ} (U : UnitaryMatrix N) (A : Hermitian N) :
    hermitianGaussianPDF (conjugate U A) = hermitianGaussianPDF A := by
  unfold hermitianGaussianPDF
  rw [hermitianEnergy_conjugate]

/-- Exact recovery of the entry Lebesgue measure by removing the GUE density. -/
theorem hermitianLebesgue_eq_unweighted_gaussian (N : ℕ) :
    hermitianLebesgue N = (gaussianHermitianLaw N).withDensity (fun A => (hermitianGaussianPDF A)⁻¹) := by
  rw [gaussianHermitianLaw_density]
  exact (withDensity_inv_same₀ (measurable_hermitianGaussianPDF N).aemeasurable
    (Filter.Eventually.of_forall (fun A => (hermitianGaussianPDF_pos A).ne'))
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_ne_top))).symm

theorem hermitianLebesgue_invariant (N : ℕ) : UnitarilyInvariant (hermitianLebesgue N) := by
  intro U
  let e := conjugationMeasurableEquiv U
  change (hermitianLebesgue N).map e = _
  have hm : Measurable (fun A : Hermitian N => (hermitianGaussianPDF A)⁻¹) :=
    (measurable_hermitianGaussianPDF N).inv
  rw [hermitianLebesgue_eq_unweighted_gaussian N, map_withDensity_equiv _ e hm]
  have hg : (gaussianHermitianLaw N).map e = gaussianHermitianLaw N := gaussianHermitianLaw_invariant N U
  rw [hg]
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro A
  change (hermitianGaussianPDF (conjugate (star U) A))⁻¹ = (hermitianGaussianPDF A)⁻¹
  rw [hermitianGaussianPDF_conjugate]

end OV.MatrixModel
