module

public import HeatFlow.DeformedGUEPasturResidual
public import HeatFlow.DeformedGUETraceConcentration
public import HeatFlow.GaussianConcentration
public import HeatFlow.HermitianCompactSupport
public import HeatFlow.PasturRTransform
public import HeatFlow.PasturWeakLimit
public import HeatFlow.PlanarStirlingTails

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory OV.MatrixModel
open scoped ENNReal Topology

namespace HeatFlow

local notation "Coordinates(" N ")" => EuclideanSpace ℂ (Fin (N : ℕ) × Fin (N : ℕ))

/-- The actual standard Gaussian coordinate fluctuation is the same finite
expectation as the fluctuation in the pinned OV Hermitian law. -/
theorem integral_coordinateResolvent_fluctuation_eq_ov (N : Size) (A : Hermitian (N : ℕ))
    (s : ℝ) (z : ℂ) (hz : 0 < z.im) :
    (∫ x, ‖Matrix.trace (deformedGUEResolventCoordinates N A s z x) / (N : ℂ) -
      cauchyTransform (meanDeformedGUELaw N s A : Measure ℝ) z‖ ∂stdGaussian (Coordinates(N))) =
    ∫ H, ‖deformedGUENormalizedResolventTrace N A s z H -
      cauchyTransform (meanDeformedGUELaw N s A : Measure ℝ) z‖ ∂gaussianHermitianLaw (N : ℕ) := by
  rw [gaussianHermitianLaw_eq_map_stdGaussian]
  let q (x : Coordinates(N)) := hermitianPart (matrixOfVector x)
  have hq : Measurable q := (measurable_hermitianPart _).comp (measurable_matrixOfVector _)
  have hcont : Continuous (fun H => ‖deformedGUENormalizedResolventTrace N A s z H -
      cauchyTransform (meanDeformedGUELaw N s A : Measure ℝ) z‖) :=
    ((continuous_deformedGUENormalizedResolventTrace N A s z hz).sub continuous_const).norm
  rw [integral_map hq.aemeasurable hcont.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by simp [q, deformedGUEResolventCoordinates,
    deformedGUENormalizedResolventTrace])

/-- The scalar Pastur residual of the actual finite mean laws tends to zero
at every fixed upper-half-plane spectral parameter. -/
theorem tendsto_pasturResidual_meanDeformedGUELaw (s : ℝ) (hs : 0 ≤ s)
    (A : ∀ N : Size, Hermitian (N : ℕ)) (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun N : Size => cauchyTransform (meanDeformedGUELaw N s (A N)) z -
      cauchyTransform (meanDeformedGUELaw N 0 (A N))
        (z - (s : ℂ) * cauchyTransform (meanDeformedGUELaw N s (A N)) z)) atTop (𝓝 0) := by
  let K := s * z.im⁻¹ ^ 2 * (4 * Real.exp (1 / 2 : ℝ) * Real.sqrt s / z.im ^ 2)
  have ht : Tendsto (fun N : Size => K * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_real_size_atTop).const_mul K
  refine squeeze_zero_norm ?_ ht
  intro N
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.pos
  have hres := norm_pasturResidual_le_resolvent_fluctuation N (A N) s hs z hz
  dsimp only at hres
  rw [integral_coordinateResolvent_fluctuation_eq_ov N (A N) s z hz] at hres
  refine hres.trans ((mul_le_mul_of_nonneg_left
    (integral_norm_resolvent_sub_meanCauchy_le finiteGaussianLipschitzConcentration N (A N) s hs z hz)
    (by positivity)).trans_eq ?_)
  dsimp only [K]
  field_simp [hN.ne', hz.ne']

/-- The actual finite deformed-GUE mean laws converge to a compact probability
with the semicircle-addition germ and the exact Biane density bound. -/
theorem exists_meanDeformedGUE_semicircleAddition
    (s : ℝ) (hs : 0 < s) (A : ∀ N : Size, Hermitian (N : ℕ))
    (μ₀ : ProbabilityMeasure ℝ) (M : ℝ) (hM : ∀ N, operatorNorm N (A N).val ≤ M)
    (hweak : Weakly atTop (fun N => eigenvalueMeasure N (A N).val)
      ((μ₀ : Measure ℝ).map Complex.ofReal)) :
    ∃ μ : ProbabilityMeasure ℝ,
      SemicircleAddition (μ₀ : Measure ℝ) s (μ : Measure ℝ) ∧
      (μ : Measure ℝ) ≤ ENNReal.ofReal (1 / (Real.pi * Real.sqrt s)) • (volume : Measure ℝ) ∧
      Weakly atTop (fun N => (meanDeformedGUELaw N s (A N) : Measure ℝ)) (μ : Measure ℝ) := by
  let μN (N : Size) := meanDeformedGUELaw N s (A N)
  let μ₀N (N : Size) := meanDeformedGUELaw N 0 (A N)
  have hsource : Weakly atTop (fun N => (μ₀N N : Measure ℝ)) (μ₀ : Measure ℝ) := by
    apply weakly_ofReal_iff.mp
    simpa only [μ₀N, map_meanDeformedGUELaw_zero] using hweak
  have hμ₀ : IsCompact (μ₀ : Measure ℝ).support :=
    isCompact_support_realWeakLimit_hermitian (fun N : Size => N) (fun N => (A N).val)
      (fun N => (A N).property) M hM μ₀ inferInstance hweak
  have hMsq (N : Size) : operatorNorm N (A N).val ^ 2 ≤ M ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hM N))).mpr (hM N)
  obtain ⟨μ, hμ, hPastur⟩ := exists_weakly_pastur_of_tight_of_residual μN μ₀N μ₀ hsource s hs
    (isTightMeasureSet_meanDeformedGUELaw A s hs.le (M ^ 2) hMsq)
    (fun z hz => tendsto_pasturResidual_meanDeformedGUELaw s hs.le A z hz)
  exact ⟨μ, semicircleAddition_of_pastur_fixedPoint μ₀ μ hμ₀ s hs.le hPastur,
    measure_le_inv_pi_mul_sqrt_of_pastur μ₀ μ s hs hPastur, hμ⟩

end HeatFlow
