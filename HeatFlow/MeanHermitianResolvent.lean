module

public import HeatFlow.HermitianResolvent
public import HeatFlow.MeanHermitianEigenvalues
public import HeatFlow.RealResolventTests

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace HeatFlow

/-- The actual real mean eigenvalue law has Cauchy transform equal to the
expected normalized trace of the actual Hermitian matrix resolvent. -/
theorem cauchyTransform_meanHermitianEigenvalueMeasure_eq_trace
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Size) (B : Ω → OV.MatrixModel.Hermitian (N : ℕ)) (hB : Measurable B)
    (z : ℂ) (hz : 0 < z.im) :
    cauchyTransform (meanHermitianEigenvalueMeasure P N B) z =
      ∫ ω, Matrix.trace (matrixResolvent N z (B ω).val) / (N : ℂ) ∂P := by
  let f := realResolventTest z hz
  let eigenvalue (i : Fin (N : ℕ)) (ω : Ω) := (OV.MatrixModel.eigenvalues (B ω)).x i
  have hm (i : Fin (N : ℕ)) : Measurable (eigenvalue i) := measurable_ordered_eigenvalue B hB i
  have hi (i : Fin (N : ℕ)) : Integrable (fun ω => f (eigenvalue i ω)) P :=
    (f.integrable (μ := P.map (eigenvalue i))).comp_measurable (hm i)
  have himap (i : Fin (N : ℕ)) : Integrable f (P.map (eigenvalue i)) :=
    (integrable_map_measure f.continuous.aestronglyMeasurable (hm i).aemeasurable).mpr (hi i)
  rw [cauchyTransform_eq_integral_realResolventTest _ z hz]
  change (∫ x, f x ∂(((N : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : Fin (N : ℕ), P.map (eigenvalue i))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => himap i)]
  have he (i : Fin (N : ℕ)) :
      (∫ x, f x ∂P.map (eigenvalue i)) = ∫ ω, f (eigenvalue i ω) ∂P :=
    integral_map (hm i).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [he, ← integral_finsetSum Finset.univ (fun i _ => hi i)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [trace_matrixResolvent_eq_sum N (B ω).val (B ω).property z hz,
    OV.MatrixModel.sum_eigenvalues (B ω) (fun x : ℝ => (z - (x : ℂ))⁻¹)]
  change ((N : ℕ) : ℝ)⁻¹ • (∑ i : Fin (N : ℕ), (z - (eigenvalue i ω : ℂ))⁻¹) = _
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]

/-- Finite identity for the actual deformed canonical GUE mean measure. -/
theorem cauchyTransform_meanDeformedGUELaw_eq_trace (N : Size) (s : ℝ)
    (A : OV.MatrixModel.Hermitian (N : ℕ)) (z : ℂ) (hz : 0 < z.im) :
    cauchyTransform (meanDeformedGUELaw N s A : Measure ℝ) z =
      ∫ H, Matrix.trace (matrixResolvent N z (A.val + finiteGUE N s H)) / (N : ℂ)
        ∂OV.MatrixModel.gaussianHermitianLaw (N : ℕ) :=
  cauchyTransform_meanHermitianEigenvalueMeasure_eq_trace
    (OV.MatrixModel.gaussianHermitianLaw (N : ℕ)) N
    (deformedGUEHermitian N s A) (measurable_deformedGUEHermitian N s A) z hz

end HeatFlow
