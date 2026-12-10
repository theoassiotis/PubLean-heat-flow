module

public import HeatFlow.ConditionalHermitianBoundary
public import HeatFlow.WeightedIntervalZeroConvergence
public import HeatFlow.RTransformUniqueness
public import HeatFlow.GaussianHermitian
public import HeatFlow.MovingAffine
public import HeatFlow.ZeroMeasureAffine
public import HeatFlow.Statements

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace HeatFlow

namespace Conditional

/-- The deformed-GUE hypothesis for Lemma 5.1 and the target-matrix
part of Theorem 1.2. It states the free-convolution witness, its Biane density
bound, the actual canonical mean limit, and the actual spectral limit under
every coupling of the Hermitian Gaussian marginals. -/
def DeformedGUESemicircleLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∀ (s : ℝ), 0 < s → ∀ (A : ∀ N : Size, OV.MatrixModel.Hermitian (N : ℕ))
    (μ₀ : ProbabilityMeasure ℝ),
    (∃ M : ℝ, ∀ N, operatorNorm N (A N).val ≤ M) →
    Weakly atTop (fun N => eigenvalueMeasure N (A N).val)
      ((μ₀ : Measure ℝ).map Complex.ofReal) →
    ∀ X : RandomMatrixSequence Ω, (∀ N, EllipticGaussian P N s (s : ℂ) (X N)) →
    ∃ μ : ProbabilityMeasure ℝ,
      SemicircleAddition (μ₀ : Measure ℝ) s (μ : Measure ℝ) ∧
      (μ : Measure ℝ) ≤ ENNReal.ofReal (1 / (Real.pi * Real.sqrt s)) • (volume : Measure ℝ) ∧
      Weakly atTop (fun N => (meanDeformedGUELaw N s (A N) : Measure ℝ)) (μ : Measure ℝ) ∧
      ∀ᵐ ω ∂P, Weakly atTop (fun N => eigenvalueMeasure N ((A N).val + X N ω))
        ((μ : Measure ℝ).map Complex.ofReal)

/-- The normalized heat-zero limit with the exact interval criterion already
discharged. The limiting mean law, its density bound and finite Gaussian
concentration are supplied by the general boundary inputs. -/
theorem ae_boundaryHeat_zeroMeasure_of_mean_and_concentration
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : ℝ) (c₀ : ℂ) (X : RandomMatrixSequence Ω)
    (hX : ∀ N, EllipticGaussian P N s c₀ (X N))
    (A : ∀ N : Size, OV.MatrixModel.Hermitian (N : ℕ))
    (M : ℝ) (hA : ∀ N, operatorNorm N (A N).val ≤ M)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμc : IsCompact μ.support)
    (C : ℝ) (hC : 0 ≤ C) (hμd : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (hmean : Weakly atTop (fun N : Size => (meanDeformedGUELaw N s (A N) : Measure ℝ)) μ)
    (hGaussian : FiniteGaussianLipschitzConcentration) :
    ∀ᵐ ω ∂P, Weakly atTop (fun N : Size => zeroMeasure N
      (covarianceHeat N c₀ (s : ℂ) ((A N).val + X N ω).charpoly)) (μ.map Complex.ofReal) := by
  obtain ⟨R₀, hR₀⟩ := hμc.isBounded.subset_closedBall (0 : ℝ)
  let R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have ha : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
  have hμI : ∀ᵐ x ∂μ, x ∈ Icc (-R) R := ha.mono fun x hx => by
    have hh := hR₀ hx
    change dist x 0 ≤ R₀ at hh
    rw [Real.dist_eq, sub_zero] at hh
    exact abs_le.mp (hh.trans (le_max_left _ _))
  let : IsProbabilityMeasure (complexArcsineMeasure R) := complexArcsineMeasure_probability R hR
  have hU := continuous_logPotential μ hμc C hC hμd
  exact ae_weakly_zeroMeasure_covarianceHeat_hermitianBoundary P s c₀ X hX A (M ^ 2)
    (fun N => (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hA N))).mpr (hA N))
    μ hμc C hC hμd hmean hGaussian (complexArcsineMeasure R)
    (isCompact_arcsineInterval R) (complexArcsineMeasure_compl_interval R)
    (weightedZeroConvergenceCriterion_complexArcsine R hR μ hμI hU)

/-- The exact Theorem 1.2 follows from the general deformed-GUE law
with bounded density and finite Gaussian concentration. Rotation, moving
translation, uniqueness, deterministic zero convergence and both almost-sure
conclusions are handled internally. -/
theorem theorem12_of_deformedGUE_and_concentration
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hLaw : DeformedGUESemicircleLaw P) (hGaussian : FiniteGaussianLipschitzConcentration)
    (s : ℝ) (u c₀ : ℂ) (A : MatrixSequence) (μ₀ : ProbabilityMeasure ℝ)
    (bN : Size → ℂ) (b : ℂ) (Z₀ Z₁ : RandomMatrixSequence Ω) :
    Draft.theorem12Target P s u c₀ A μ₀ bN b Z₀ Z₁ := by
  unfold Draft.theorem12Target
  intro hs hu _ hAH hAop hAweak hb hZ₀ hZ₁
  dsimp only
  let B (N : Size) : OV.MatrixModel.Hermitian (N : ℕ) := ⟨A N, hAH N⟩
  let X₀ : RandomMatrixSequence Ω := fun N ω => u⁻¹ • Z₀ N ω
  let X₁ : RandomMatrixSequence Ω := fun N ω => u⁻¹ • Z₁ N ω
  let c₁ := (s : ℂ) * u ^ 2
  have hu0 : u ≠ 0 := by intro he; simp [he] at hu
  have hdiv (c : ℂ) : (u⁻¹) ^ 2 * c = c / u ^ 2 := by
    field_simp [hu0]
  have h_c₁ : c₁ / u ^ 2 = (s : ℂ) := by
    dsimp only [c₁]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hu0)
  have hinv : ‖u⁻¹‖ = 1 := by simp only [norm_inv, hu, inv_one]
  have hX₀ (N : Size) : EllipticGaussian P N s (c₀ / u ^ 2) (X₀ N) := by
    rw [← hdiv c₀]
    exact (hZ₀ N).rotate u⁻¹ hinv
  have hX₁ (N : Size) : EllipticGaussian P N s (s : ℂ) (X₁ N) := by
    rw [← h_c₁, ← hdiv c₁]
    exact (hZ₁ N).rotate u⁻¹ hinv
  obtain ⟨μ, hadd, hdensity, hmean, htarget⟩ := hLaw s hs B μ₀ hAop hAweak X₁ hX₁
  obtain ⟨M, hM⟩ := hAop
  have hheat := ae_boundaryHeat_zeroMeasure_of_mean_and_concentration P s (c₀ / u ^ 2) X₀ hX₀
    B M hM (μ : Measure ℝ) hadd.2.1 (1 / (Real.pi * Real.sqrt s)) (by positivity)
    hdensity hmean hGaussian
  refine ⟨μ, hadd, fun ν hν => ProbabilityMeasure.toMeasure_injective (hν.probability_unique hadd), ?_⟩
  have hlim : ((μ : Measure ℝ).map Complex.ofReal).map (fun z => b + u * z) =
      affineReal b u (μ : Measure ℝ) := by
    rw [Measure.map_map (by fun_prop) Complex.measurable_ofReal]
    rfl
  have hscalar (N : Size) : Matrix.scalar (Fin (N : ℕ)) (bN N) = bN N • (1 : Mat N) := by
    ext i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  filter_upwards [hheat, htarget] with ω hh ht
  constructor
  · have hm := hh.moving_affine (fun N => isProbabilityMeasure_zeroMeasure_heat_charpoly N
      (c₀ / u ^ 2 - (s : ℂ)) ((B N).val + X₀ N ω)) (by infer_instance) hb
      (tendsto_const_nhds (x := u))
    have he (N : Size) :
        zeroMeasure N (covarianceHeat N c₀ c₁
          (bN N • (1 : Mat N) + u • A N + Z₀ N ω).charpoly) =
        (zeroMeasure N (covarianceHeat N (c₀ / u ^ 2) (s : ℂ)
          ((B N).val + X₀ N ω).charpoly)).map (fun z => bN N + u * z) := by
      have h := zeroMeasure_covarianceHeat_charpoly_affine N ((B N).val + X₀ N ω) c₀ c₁
        u (bN N) hu0
      have hmat := affine_matrix_normalization N (A N) (Z₀ N ω) u (bN N) hu0
      change Matrix.scalar (Fin (N : ℕ)) (bN N) + u • ((B N).val + X₀ N ω) = _ at hmat
      rw [hmat, hscalar, h_c₁] at h
      exact h
    simpa only [← he, hlim] using hm
  · have hm := ht.moving_affine (fun N => isProbabilityMeasure_eigenvalueMeasure N
      ((B N).val + X₁ N ω)) (by infer_instance) hb (tendsto_const_nhds (x := u))
    have he (N : Size) : eigenvalueMeasure N
        (bN N • (1 : Mat N) + u • A N + Z₁ N ω) =
        (eigenvalueMeasure N ((B N).val + X₁ N ω)).map (fun z => bN N + u * z) := by
      have h := eigenvalueMeasure_affine_of_ne_zero N ((B N).val + X₁ N ω) u (bN N) hu0
      have hmat := affine_matrix_normalization N (A N) (Z₁ N ω) u (bN N) hu0
      change Matrix.scalar (Fin (N : ℕ)) (bN N) + u • ((B N).val + X₁ N ω) = _ at hmat
      rw [hmat, hscalar] at h
      exact h
    simpa only [← he, hlim] using hm

end Conditional
end HeatFlow
