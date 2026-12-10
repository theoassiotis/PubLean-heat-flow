module

public import HeatFlow.DeformedGUETraceConcentration
public import HeatFlow.BoundedLipschitzWeakTests

/-! Actual deformed-GUE spectral convergence from its actual mean law.
Only the generic Gaussian concentration proposition is retained as an input. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Matrix
open OV.MatrixModel
open scoped Topology ENNReal

namespace HeatFlow

private theorem integral_eigenvalueMeasure_real_projection (N : Size) (B : Mat N)
    (hB : B.IsHermitian) (f : ℂ → ℝ) :
    (∫ z, f z ∂eigenvalueMeasure N B) =
      ∫ z : ℂ, f (z.re:ℂ) ∂eigenvalueMeasure N B := by
  rw [integral_eigenvalueMeasure_of_isHermitian N B hB f,
    integral_eigenvalueMeasure_of_isHermitian N B hB (fun z : ℂ => f (z.re:ℂ))]
  simp only [Complex.ofReal_re]

/-- The actual empirical deformed-GUE laws converge almost surely whenever their actual
canonical mean laws converge. Every coupling of the prescribed marginals is allowed. -/
theorem ae_weakly_deformedGUE_eigenvalueMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    (hGaussian : FiniteGaussianLipschitzConcentration) (P : Measure Ω) [IsProbabilityMeasure P]
    (s : ℝ) (A : ∀ N : Size, Hermitian (N:ℕ)) (X : RandomMatrixSequence Ω)
    (hX : ∀ N, EllipticGaussian P N s (s:ℂ) (X N))
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Weakly atTop (fun N => (meanDeformedGUELaw N s (A N) : Measure ℝ)) μ) :
    ∀ᵐ ω ∂P, Weakly atTop (fun N => eigenvalueMeasure N ((A N).val+X N ω))
      (μ.map Complex.ofReal) := by
  apply ae_weakly_of_ae_tendsto_integral_lipschitz P atTop
    (fun ω N => eigenvalueMeasure N ((A N).val+X N ω)) (μ.map Complex.ofReal)
    (fun ω N => isProbabilityMeasure_eigenvalueMeasure N _)
    (by infer_instance)
  intro f hflip
  obtain ⟨L,hf⟩ := hflip
  let g : BoundedContinuousFunction ℝ ℝ :=
    f.compContinuous ⟨Complex.ofReal, Complex.continuous_ofReal⟩
  have hg : LipschitzWith L g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (f (x:ℂ)) (f (y:ℂ)) ≤ (L:ℝ)*dist x y
    simpa only [Complex.isometry_ofReal.dist_eq] using hf.dist_le_mul (x:ℂ) (y:ℂ)
  have hcenter := ae_tendsto_empiricalTrace_sub_mean_of_gaussian_concentration
    P X s hX hGaussian A L g hg
  have hherm : ∀ᵐ ω ∂P, ∀ N : Size, (X N ω).IsHermitian :=
    ae_all_iff.mpr (fun N => (hX N).ae_isHermitian)
  have hm := hmean g
  have ht : (∫ z, f z ∂μ.map Complex.ofReal) = ∫ x, g x ∂μ := by
    rw [integral_map Complex.measurable_ofReal.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  rw [ht]
  filter_upwards [hcenter,hherm] with ω hω hH
  have hh := hω.add hm
  have he (N : Size) : (∫ z : ℂ, g z.re ∂eigenvalueMeasure N ((A N).val+X N ω)) =
      ∫ z, f z ∂eigenvalueMeasure N ((A N).val+X N ω) := by
    change (∫ z : ℂ, f (z.re:ℂ) ∂eigenvalueMeasure N ((A N).val+X N ω)) = _
    exact (integral_eigenvalueMeasure_real_projection N _ ((A N).property.add (hH N)) f).symm
  simpa only [sub_add_cancel, zero_add, he] using hh

end HeatFlow
