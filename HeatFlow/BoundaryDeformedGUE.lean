module

public import HeatFlow.Theorem12
public import HeatFlow.RealWassersteinCoupling
public import HeatFlow.DeformedGUEDeterminantLimit

@[expose] public section
noncomputable section

open Filter MeasureTheory OV.MatrixModel
open scoped ENNReal Topology

namespace HeatFlow

private theorem integrable_sq_of_compact_real_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support) : Integrable (fun x : ℝ => x ^ 2) μ := by
  have h := (continuous_id.pow 2).continuousOn.integrableOn_compact (μ := μ) hK
  have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at h

/-- The actual finite mean laws converge in the paper's literal Wasserstein
distance as soon as their weak limit has the checked density. -/
theorem tendsto_wassersteinOne_meanDeformedGUELaw
    (A : ∀ N : Size, Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s)
    (M : ℝ) (hM : ∀ N, operatorNorm N (A N).val ≤ M)
    (μ : ProbabilityMeasure ℝ)
    (C : ℝ) (hμ : (μ : Measure ℝ) ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (hmean : Weakly atTop (fun N : Size => (meanDeformedGUELaw N s (A N) : Measure ℝ)) μ) :
    Tendsto (fun N : Size => realWassersteinOne (meanDeformedGUELaw N s (A N)) μ)
      atTop (𝓝 0) := by
  let : NullSingletonClass (μ : Measure ℝ) := nullSingletonClass_of_le_smul_volume μ C hμ
  have hMsq (N : Size) : operatorNorm N (A N).val ^ 2 ≤ M ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hM N))).mpr (hM N)
  apply Weakly.tendsto_realWassersteinOne_of_uniform_secondMoment
    (fun N => meanDeformedGUELaw N s (A N)) μ hmean
    (fun N => integrable_sq_meanDeformedGUELaw N s hs (A N)) (M ^ 2 + s)
  intro N
  exact (integral_sq_meanDeformedGUELaw_le N s hs (A N)).trans (by linarith [hMsq N])

/-- The source assertions of Lemma 5.1 for the actual deformed GUE laws.
They include the deterministic mean Wasserstein limit and the logarithmic
potential on the complex plane. -/
theorem exists_deformedGUE_law_and_wassersteinOne
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : ℝ) (hs : 0 < s) (A : ∀ N : Size, Hermitian (N : ℕ))
    (μ₀ : ProbabilityMeasure ℝ) (M : ℝ) (hM : ∀ N, operatorNorm N (A N).val ≤ M)
    (hweak : Weakly atTop (fun N => eigenvalueMeasure N (A N).val)
      ((μ₀ : Measure ℝ).map Complex.ofReal))
    (X : RandomMatrixSequence Ω) (hX : ∀ N, EllipticGaussian P N s (s : ℂ) (X N)) :
    ∃ μ : ProbabilityMeasure ℝ,
      SemicircleAddition (μ₀ : Measure ℝ) s (μ : Measure ℝ) ∧
      (∀ᵐ ω ∂P, Weakly atTop (fun N => eigenvalueMeasure N ((A N).val + X N ω))
        ((μ : Measure ℝ).map Complex.ofReal)) ∧
      Tendsto (fun N : Size => realWassersteinOne (meanDeformedGUELaw N s (A N)) μ) atTop (𝓝 0) ∧
      (μ : Measure ℝ) ≤ ENNReal.ofReal (1 / (Real.pi * Real.sqrt s)) • (volume : Measure ℝ) ∧
      Continuous (logPotential (μ : Measure ℝ)) := by
  obtain ⟨μ, hadd, hdensity, hmean, hae⟩ := deformedGUESemicircleLaw P s hs A μ₀
    ⟨M, hM⟩ hweak X hX
  let C := 1 / (Real.pi * Real.sqrt s)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  exact ⟨μ, hadd, hae,
    tendsto_wassersteinOne_meanDeformedGUELaw A s hs.le M hM μ C hdensity hmean,
    hdensity, continuous_logPotential μ hadd.2.1 C hC hdensity⟩

/-- The finite cutoff estimate of §5 with the literal transportation cost
between the actual mean law and the limiting probability. -/
theorem weightedGUECharpolyExpectation_le_wassersteinOne (N : Size)
    (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s)
    (μ : ProbabilityMeasure ℝ) (hK : IsCompact (μ : Measure ℝ).support)
    (C : ℝ) (hC : 0 ≤ C) (hμ : (μ : Measure ℝ) ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (T : ℝ) (z : ℂ) :
    weightedGUECharpolyExpectation N A s μ z ≤
      Real.exp (2 * (N : ℝ) *
        (Real.exp T * realWassersteinOne (meanDeformedGUELaw N s A) μ +
          2 * C * Real.exp (-T) + s * Real.exp (2 * T) / (N : ℝ))) := by
  let ν := meanDeformedGUELaw N s A
  have hfirstν := integrable_id_meanDeformedGUELaw N s hs A
  have hfirstμ := integrable_id_of_integrable_sq (μ : Measure ℝ)
    (integrable_sq_of_compact_real_support μ hK)
  have htransport₀ := lipschitzIntegralTransportBound_realWassersteinOne ν μ hfirstν hfirstμ
  have htransport : LipschitzIntegralTransportBound μ ν (realWassersteinOne ν μ) := by
    refine ⟨htransport₀.1, fun K f hf hfμ hfν => ?_⟩
    rw [abs_sub_comm]
    exact htransport₀.2 K f hf hfν hfμ
  apply weighted_charpoly_bound_deformedFiniteGUE_of_exponentialMoment N A s hs μ ν hK C hC hμ
    (realWassersteinOne ν μ) htransport hfirstν T z
  have hExp := integral_exp_regularizedTrace_deformedFiniteGUE_of_gaussian_concentration
    finiteGaussianLipschitzConcentration N A s T hs z
  rw [integral_regularizedTrace_deformedFiniteGUE N A s hs T z, ← mul_assoc] at hExp
  exact hExp

/-- The §5 determinant estimate from the paper's Wasserstein comparison.
The error is uniform in the whole complex spectral parameter. -/
theorem eventually_log_deformedGUECharpolyExpectation_le_of_wassersteinOne
    (A : ∀ N : Size, Hermitian (N : ℕ)) (s : ℝ) (hs : 0 < s)
    (μ : ProbabilityMeasure ℝ) (hK : IsCompact (μ : Measure ℝ).support)
    (C : ℝ) (hC : 0 ≤ C) (hμ : (μ : Measure ℝ) ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (hW : Tendsto (fun N : Size => realWassersteinOne (meanDeformedGUELaw N s (A N)) μ)
      atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : Size in atTop, ∀ z : ℂ,
      Real.log (deformedGUECharpolyExpectation N (A N) s z) / (2 * (N : ℝ)) -
        logPotential μ z ≤ ε := by
  have hbound := eventually_uniform_exp_bound _ hW C s
    (fun N z => weightedGUECharpolyExpectation N (A N) s μ z)
    (fun N T _ z => weightedGUECharpolyExpectation_le_wassersteinOne N (A N) s hs.le μ hK C hC hμ T z)
    ε hε
  filter_upwards [hbound] with N hN z
  exact log_deformedGUECharpolyExpectation_le_of_weighted_bound N (A N) s hs μ z ε (hN z)

/-- Source Lemma 5.2 follows from the actual deformed-GUE mean law and the
finite transportation bound. The eventual estimate holds for every complex
spectral parameter, hence on each compact real interval in the paper. -/
theorem exists_semicircleAddition_eventually_log_integral_det_sq_le_globally
    (s : ℝ) (hs : 0 < s) (A : ∀ N : Size, Hermitian (N : ℕ))
    (μ₀ : ProbabilityMeasure ℝ) (M : ℝ) (hM : ∀ N, operatorNorm N (A N).val ≤ M)
    (hweak : Weakly atTop (fun N => eigenvalueMeasure N (A N).val)
      ((μ₀ : Measure ℝ).map Complex.ofReal)) :
    ∃ μ : ProbabilityMeasure ℝ,
      SemicircleAddition (μ₀ : Measure ℝ) s (μ : Measure ℝ) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : Size in atTop, ∀ z : ℂ,
        Real.log (∫ H, ‖(Matrix.scalar (Fin (N : ℕ)) z - (A N).val - finiteGUE N s H).det‖ ^ 2
          ∂gaussianHermitianLaw (N : ℕ)) / (2 * (N : ℝ)) - logPotential (μ : Measure ℝ) z ≤ ε := by
  obtain ⟨μ, hadd, hdensity, hmean⟩ := exists_meanDeformedGUE_semicircleAddition s hs A μ₀ M hM hweak
  let C := 1 / (Real.pi * Real.sqrt s)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW := tendsto_wassersteinOne_meanDeformedGUELaw A s hs.le M hM μ C hdensity hmean
  refine ⟨μ, hadd, fun ε hε => ?_⟩
  simpa only [deformedGUECharpolyExpectation_eq_integral_det] using
    eventually_log_deformedGUECharpolyExpectation_le_of_wassersteinOne A s hs μ hadd.2.1 C hC hdensity hW ε hε

/-- Proposition 6.2 at the real boundary, with the existence of the
semicircle-addition law and the almost-sure zero limit both discharged. -/
theorem exists_semicircleAddition_ae_weakly_boundaryHeat_zeroMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : ℝ) (hs : 0 < s) (c₀ : ℂ) (A : ∀ N : Size, Hermitian (N : ℕ))
    (μ₀ : ProbabilityMeasure ℝ) (M : ℝ) (hM : ∀ N, operatorNorm N (A N).val ≤ M)
    (hweak : Weakly atTop (fun N => eigenvalueMeasure N (A N).val)
      ((μ₀ : Measure ℝ).map Complex.ofReal))
    (X : RandomMatrixSequence Ω) (hX : ∀ N, EllipticGaussian P N s c₀ (X N)) :
    ∃ μ : ProbabilityMeasure ℝ,
      SemicircleAddition (μ₀ : Measure ℝ) s (μ : Measure ℝ) ∧
      ∀ᵐ ω ∂P, Weakly atTop (fun N => zeroMeasure N
        (covarianceHeat N c₀ (s : ℂ) ((A N).val + X N ω).charpoly))
        ((μ : Measure ℝ).map Complex.ofReal) := by
  obtain ⟨μ, hadd, hdensity, hmean⟩ := exists_meanDeformedGUE_semicircleAddition s hs A μ₀ M hM hweak
  exact ⟨μ, hadd, Conditional.ae_boundaryHeat_zeroMeasure_of_mean_and_concentration P s c₀ X hX
    A M hM μ hadd.2.1 (1 / (Real.pi * Real.sqrt s)) (by positivity) hdensity hmean
    finiteGaussianLipschitzConcentration⟩

end HeatFlow
