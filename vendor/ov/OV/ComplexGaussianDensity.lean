module

public import OV.GaussianCoordinates
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # The scalar complex Gaussian density -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Module WithLp Finset Set
open scoped ENNReal

namespace OV.MatrixModel

theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  have hm : Measurable (s.indicator (fun y => f (e.symm y))) :=
    (hf.comp e.symm.measurable).indicator hs
  rw [lintegral_map hm e.measurable]
  apply lintegral_congr
  intro x
  simp [Set.indicator, Set.mem_preimage]; rfl

theorem stdGaussian_complex_eq_prod : stdGaussian ℂ =
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.measurableEquivRealProd.symm := by
  rw [← (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq,
    Measure.map_map Complex.measurableEquivRealProd.symm.measurable
      MeasurableEquiv.finTwoArrow.measurable,
    stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI]
  congr 1
  funext x
  simp [Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two,
    Complex.measurableEquivRealProd, Complex.equivRealProdCLM_symm_apply]

noncomputable def complexGaussianPDF (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2) / 2))

theorem complexGaussianPDF_eq (z : ℂ) :
    gaussianPDF 0 1 z.re * gaussianPDF 0 1 z.im = complexGaussianPDF z := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z.re)]
  unfold complexGaussianPDF
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simpa only [Complex.normSq_apply, pow_two] using (Complex.normSq_eq_norm_sq z).symm
  have hπ : 0 < 2 * Real.pi := by positivity
  have hs := Real.sq_sqrt hπ.le
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [inv_pow, hs]
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
        (Real.exp (-(z.re ^ 2) / 2) * Real.exp (-(z.im ^ 2) / 2)) := by ring
    _ = _ := by
      rw [hc, ← Real.exp_add, hnorm]
      congr 2
      ring

theorem stdGaussian_complex_density : stdGaussian ℂ = volume.withDensity complexGaussianPDF := by
  rw [stdGaussian_complex_eq_prod]
  simp only [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
  have hm : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  rw [prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    map_withDensity_equiv _ Complex.measurableEquivRealProd.symm hm]
  have he : (volume.prod volume : Measure (ℝ × ℝ)).map Complex.measurableEquivRealProd.symm =
      (volume : Measure ℂ) := by
    change (volume : Measure (ℝ × ℝ)).map Complex.measurableEquivRealProd.symm = _
    exact Complex.volume_preserving_equiv_real_prod.symm.map_eq
  rw [he]
  congr 1
  funext z
  exact complexGaussianPDF_eq z

end OV.MatrixModel
