module

public import OV.HermitianGaussianEntryLaw
public import OV.StandardComplexDensity
public import OV.HermitianQuadraticEnergy

/-! # Exact GUE density relative to independent-entry Hermitian Lebesgue measure -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace OV.MatrixModel

noncomputable def gaussianEntryPDF {N : ℕ} (c : HermitianEntryCoordinates N) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (c.1 i)) *
    ENNReal.ofReal (∏ p, standardComplexPDFReal (c.2 p))

theorem measurable_gaussianEntryPDF (N : ℕ) : Measurable (@gaussianEntryPDF N) := by
  unfold gaussianEntryPDF standardComplexPDFReal
  fun_prop

theorem gaussianEntryLaw_density (N : ℕ) :
    gaussianEntryLaw N = (hermitianEntryVolume N).withDensity gaussianEntryPDF := by
  have hR : Measure.pi (fun _ : Fin N => gaussianReal 0 1) =
      (volume : Measure (Fin N → ℝ)).withDensity
        (fun c => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (c i))) := by
    calc
      _ = Measure.pi (fun _ : Fin N => (volume : Measure ℝ).withDensity
          (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t))) := by
        congr 1
        funext i
        rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0), gaussianPDF_def]
      _ = _ := OV.finitePi_withDensity (fun _ => volume) (fun _ : Fin N => gaussianPDFReal 0 1)
        (fun _ => integrable_gaussianPDFReal 0 1) (fun _ => gaussianPDFReal_nonneg 0 1)
  have hC : Measure.pi (fun _ : StrictUpperIndex N => standardComplexGaussian) =
      (volume : Measure (StrictUpperIndex N → ℂ)).withDensity
        (fun c => ENNReal.ofReal (∏ p, standardComplexPDFReal (c p))) := by
    simp_rw [standardComplexGaussian_density]
    exact OV.finitePi_withDensity (fun _ => volume) (fun _ : StrictUpperIndex N => standardComplexPDFReal)
      (fun _ => integrable_standardComplexPDFReal) (fun _ z => (standardComplexPDFReal_pos z).le)
  have hmR : Measurable (fun c : Fin N → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (c i))) := by fun_prop
  have hmC : Measurable (fun c : StrictUpperIndex N → ℂ => ENNReal.ofReal (∏ p, standardComplexPDFReal (c p))) := by
    unfold standardComplexPDFReal
    fun_prop
  rw [gaussianEntryLaw, hR, hC, prod_withDensity hmR hmC]
  rfl

noncomputable def hermitianGaussianConstant (N : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ N * (Real.pi⁻¹) ^ Fintype.card (StrictUpperIndex N)

noncomputable def hermitianGaussianPDF {N : ℕ} (A : Hermitian N) : ℝ≥0∞ :=
  ENNReal.ofReal (hermitianGaussianConstant N * Real.exp (-hermitianEnergy A / 2))

theorem hermitianGaussianConstant_pos (N : ℕ) : 0 < hermitianGaussianConstant N := by
  unfold hermitianGaussianConstant
  positivity

theorem gaussianEntryPDF_eq_hermitian {N : ℕ} (A : Hermitian N) :
    gaussianEntryPDF (entryCoordinates A) = hermitianGaussianPDF A := by
  rw [gaussianEntryPDF, ← ENNReal.ofReal_mul
    (Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg 0 1 ((entryCoordinates A).1 i)))]
  congr 1
  simp only [entryCoordinates, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    standardComplexPDFReal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  change _ = hermitianGaussianConstant N * Real.exp (-hermitianEnergy A / 2)
  rw [hermitianEnergy_eq_entryCoordinates, hermitianGaussianConstant]
  simp only [← Finset.sum_div, Finset.sum_neg_distrib]
  have he : -(∑ i, (A.val i i).re^2) / 2 + -(∑ p : StrictUpperIndex N, ‖A.val p.val.1 p.val.2‖^2) =
      -((∑ i, (A.val i i).re^2) + 2 * ∑ p : StrictUpperIndex N, ‖A.val p.val.1 p.val.2‖^2) / 2 := by ring
  rw [he]

theorem gaussianHermitianLaw_density (N : ℕ) :
    gaussianHermitianLaw N = (hermitianLebesgue N).withDensity hermitianGaussianPDF := by
  rw [← gaussianEntryLaw_map_fromEntryCoordinates N, gaussianEntryLaw_density]
  change ((hermitianEntryVolume N).withDensity gaussianEntryPDF).map
    (entryCoordinatesMeasurableEquiv N).symm = _
  rw [map_withDensity_equiv _ _ (measurable_gaussianEntryPDF N)]
  change (hermitianLebesgue N).withDensity (fun A => gaussianEntryPDF (entryCoordinates A)) = _
  simp_rw [gaussianEntryPDF_eq_hermitian]

theorem hermitianGaussianPDF_pos {N : ℕ} (A : Hermitian N) : 0 < hermitianGaussianPDF A :=
  ENNReal.ofReal_pos.mpr (mul_pos (hermitianGaussianConstant_pos N) (Real.exp_pos _))

theorem measurable_hermitianGaussianPDF (N : ℕ) : Measurable (@hermitianGaussianPDF N) := by
  have he : @hermitianGaussianPDF N = gaussianEntryPDF ∘ entryCoordinates := by
    funext A; exact (gaussianEntryPDF_eq_hermitian A).symm
  rw [he]
  exact (measurable_gaussianEntryPDF N).comp (continuous_entryCoordinates N).measurable

end OV.MatrixModel
