module

public import HeatFlow.DeformedGUEMeanLimit
public import HeatFlow.GUERegularizedDeterminant
public import HeatFlow.GaussianLipschitzConcentration
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The literal logarithmic determinant expectation bound of arXiv:2608.05185v2,
Lemma 5.2, Eq. (48). -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open MeasureTheory.Measure
open OV.MatrixModel
open scoped Topology ENNReal NNReal
namespace HeatFlow

/-- Every nonempty open set has positive actual standard Gaussian mass. -/
theorem isOpenPosMeasure_stdGaussian_finite (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsOpenPosMeasure (stdGaussian E) := by
  have : IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  rw [stdGaussian]
  apply Continuous.isOpenPosMeasure_map
  · fun_prop
  · intro x
    exact ⟨fun i => stdOrthonormalBasis ℝ E |>.repr x i,
      (stdOrthonormalBasis ℝ E).sum_repr x⟩

/-- The actual OV Hermitian Gaussian law has full topological support. -/
theorem isOpenPosMeasure_gaussianHermitianLaw (n : ℕ) :
    IsOpenPosMeasure (gaussianHermitianLaw n) := by
  have := isOpenPosMeasure_stdGaussian_finite (EuclideanSpace ℂ (Fin n × Fin n))
  rw [gaussianHermitianLaw_eq_map_stdGaussian]
  have hc : Continuous (fun v : EuclideanSpace ℂ (Fin n × Fin n) =>
      hermitianPart (matrixOfVector v)) := by
    apply Continuous.subtype_mk
    change Continuous (fun v : EuclideanSpace ℂ (Fin n × Fin n) =>
      (2 : ℂ)⁻¹ • (matrixOfVector v + star (matrixOfVector v)))
    unfold matrixOfVector
    fun_prop
  apply hc.isOpenPosMeasure_map
  intro H
  let v : EuclideanSpace ℂ (Fin n × Fin n) := WithLp.toLp 2 (fun ij => H.val ij.2 ij.1)
  refine ⟨v, ?_⟩
  apply Subtype.ext
  have hm : matrixOfVector v = H.val := by ext i j; rfl
  change (hermitianPart (matrixOfVector v)).val = H.val
  rw [hm]
  change (2 : ℂ)⁻¹ • (H.val + star H.val) = H.val
  rw [H.property.star_eq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- The unweighted actual finite deformed-GUE determinant second moment. -/
def deformedGUECharpolyExpectation (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) (z : ℂ) : ℝ :=
  ∫ H, ‖(deformedFiniteGUE N A s H).val.charpoly.eval z‖ ^ 2 ∂gaussianHermitianLaw (N : ℕ)

/-- Some Hermitian input makes the deformed determinant nonzero at any fixed spectral point. -/
theorem exists_deformedFiniteGUE_charpoly_eval_ne_zero
    (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 < s) (z : ℂ) :
    ∃ H : Hermitian (N : ℕ), (deformedFiniteGUE N A s H).val.charpoly.eval z ≠ 0 := by
  let t : ℝ := z.re + 1
  let α : ℝ := Real.sqrt (s / (N : ℝ))
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hs (by exact_mod_cast N.pos))
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  let B : Mat N := (t : ℂ) • (1 : Mat N)
  have hB : B.IsHermitian := (Matrix.isHermitian_one).smul (by simp [IsSelfAdjoint])
  let H : Hermitian (N : ℕ) :=
    ⟨((α : ℂ)⁻¹) • (B - A.val), (hB.sub A.property).smul (by simp [α, IsSelfAdjoint])⟩
  refine ⟨H, ?_⟩
  have he : (deformedFiniteGUE N A s H).val = B := by
    change A.val + (α : ℂ) • ((α : ℂ)⁻¹ • (B - A.val)) = B
    rw [smul_smul, mul_inv_cancel₀ hαc, one_smul, add_sub_cancel]
  rw [he, Matrix.eval_charpoly]
  have hzt : z - (t : ℂ) ≠ 0 := by
    intro hh
    have hr := congrArg Complex.re hh
    simp [t] at hr
  have hm : Matrix.scalar (Fin (N : ℕ)) z - B =
      Matrix.diagonal (fun _ : Fin (N : ℕ) => z - (t : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar, B, hij]
  rw [hm, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hzt)

/-- Strict positivity makes the source's literal real logarithm legitimate. -/
theorem deformedGUECharpolyExpectation_pos
    (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 < s) (z : ℂ) :
    0 < deformedGUECharpolyExpectation N A s z := by
  have := isOpenPosMeasure_gaussianHermitianLaw (N : ℕ)
  let f : Hermitian (N : ℕ) → ℝ := fun H =>
    ‖(deformedFiniteGUE N A s H).val.charpoly.eval z‖ ^ 2
  have hf : Continuous f := by
    dsimp [f]
    have hc : Continuous (fun B : Hermitian (N : ℕ) => ‖B.val.charpoly.eval z‖ ^ 2) := by
      simp_rw [Matrix.eval_charpoly]
      fun_prop
    exact hc.comp (continuous_deformedFiniteGUE N A s)
  obtain ⟨H, hH⟩ := exists_deformedFiniteGUE_charpoly_eval_ne_zero N A s hs z
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
    (integrable_norm_charpoly_sq_deformedFiniteGUE N A s hs.le z)).mpr
  exact (isOpen_ne_fun hf continuous_const).measure_pos (gaussianHermitianLaw (N : ℕ))
    ⟨H, pow_ne_zero 2 (norm_ne_zero_iff.mpr hH)⟩

/-- The characteristic-polynomial notation is the literal determinant in source Eq. (48). -/
theorem deformedGUECharpolyExpectation_eq_integral_det
    (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) (z : ℂ) :
    deformedGUECharpolyExpectation N A s z =
      ∫ H, ‖(Matrix.scalar (Fin (N : ℕ)) z - A.val - finiteGUE N s H).det‖ ^ 2
        ∂gaussianHermitianLaw (N : ℕ) := by
  simp only [deformedGUECharpolyExpectation, Matrix.eval_charpoly, deformedFiniteGUE,
    sub_add_eq_sub_sub]

/-- The weight can be factored outside the actual determinant expectation. -/
theorem weightedGUECharpolyExpectation_eq_mul
    (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) (μ : Measure ℝ) (z : ℂ) :
    weightedGUECharpolyExpectation N A s μ z = deformedGUECharpolyExpectation N A s z *
      Real.exp (-2 * (N : ℝ) * logPotential μ z) := by
  unfold weightedGUECharpolyExpectation deformedGUECharpolyExpectation
  exact integral_mul_const _ _

/-- A finite weighted bound implies the source's logarithmic bound, with positivity discharged. -/
theorem log_deformedGUECharpolyExpectation_le_of_weighted_bound
    (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 < s)
    (μ : Measure ℝ) (z : ℂ) (ε : ℝ)
    (hbound : weightedGUECharpolyExpectation N A s μ z ≤ Real.exp (2 * (N : ℝ) * ε)) :
    Real.log (deformedGUECharpolyExpectation N A s z) / (2 * (N : ℝ)) - logPotential μ z ≤ ε := by
  have hpos := deformedGUECharpolyExpectation_pos N A s hs z
  have hw : 0 < weightedGUECharpolyExpectation N A s μ z := by
    rw [weightedGUECharpolyExpectation_eq_mul]
    exact mul_pos hpos (Real.exp_pos _)
  have hlog := (Real.log_le_iff_le_exp hw).mpr hbound
  rw [weightedGUECharpolyExpectation_eq_mul, Real.log_mul hpos.ne' (Real.exp_pos _).ne',
    Real.log_exp] at hlog
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.pos
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))]
  nlinarith

/-- Actual Gaussian concentration and a fixed compact mean-law witness imply the
uniform logarithmic determinant bound on every compact complex set. -/
theorem eventually_log_deformedGUECharpolyExpectation_le_of_mean_limit
    (A : ∀ N : Size, Hermitian (N : ℕ)) (s : ℝ) (hs : 0 < s)
    (R : ℝ) (hA : ∀ N, operatorNorm N (A N).val ^ 2 ≤ R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμcompact : IsCompact μ.support)
    (C : ℝ) (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (hmean : Weakly atTop (fun N : Size => (meanDeformedGUELaw N s (A N) : Measure ℝ)) μ)
    (K : Set ℂ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : Size in atTop, ∀ z ∈ K,
      Real.log (deformedGUECharpolyExpectation N (A N) s z) / (2 * (N : ℝ)) -
        logPotential μ z ≤ ε := by
  have hb := eventually_weightedGUECharpolyExpectation_le_exp A s hs.le R hA μ hμcompact
    C hC hμ hmean K hK (fun N T _ z _ =>
      integral_exp_regularizedTrace_deformedFiniteGUE_of_gaussian_concentration
        finiteGaussianLipschitzConcentration N (A N) s T hs.le z) ε hε
  filter_upwards [hb] with N hN z hz
  exact log_deformedGUECharpolyExpectation_le_of_weighted_bound N (A N) s hs μ z ε (hN z hz)

/-- Source Lemma 5.2's one-sided eventual formulation for a fixed mean-law witness,
including every compact real interval and the literal determinant expectation. -/
theorem eventually_log_integral_det_sq_le_of_mean_limit
    (A : ∀ N : Size, Hermitian (N : ℕ)) (s : ℝ) (hs : 0 < s)
    (R : ℝ) (hA : ∀ N, operatorNorm N (A N).val ^ 2 ≤ R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμcompact : IsCompact μ.support)
    (C : ℝ) (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (hmean : Weakly atTop (fun N : Size => (meanDeformedGUELaw N s (A N) : Measure ℝ)) μ)
    (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : Size in atTop, ∀ x ∈ K,
      Real.log (∫ H, ‖(Matrix.scalar (Fin (N : ℕ)) (x : ℂ) - (A N).val - finiteGUE N s H).det‖ ^ 2
        ∂gaussianHermitianLaw (N : ℕ)) / (2 * (N : ℝ)) - logPotential μ (x : ℂ) ≤ ε := by
  have hb := eventually_log_deformedGUECharpolyExpectation_le_of_mean_limit A s hs R hA
    μ hμcompact C hC hμ hmean (Complex.ofReal '' K) (hK.image Complex.continuous_ofReal) ε hε
  filter_upwards [hb] with N hN x hx
  simpa only [deformedGUECharpolyExpectation_eq_integral_det] using hN (x : ℂ) ⟨x, hx, rfl⟩

/-- Source Lemma 5.2 for the limit identified by the exact semicircle-addition germ.
The mean weak limit, bounded density, and sharp concentration are all proved inputs. -/
theorem eventually_log_integral_det_sq_le_of_semicircleAddition
    (s : ℝ) (hs : 0 < s) (A : ∀ N : Size, Hermitian (N : ℕ))
    (μ₀ : ProbabilityMeasure ℝ) (M : ℝ) (hM : ∀ N, operatorNorm N (A N).val ≤ M)
    (hweak : Weakly atTop (fun N => eigenvalueMeasure N (A N).val)
      ((μ₀ : Measure ℝ).map Complex.ofReal))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hadd : SemicircleAddition (μ₀ : Measure ℝ) s μ)
    (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : Size in atTop, ∀ x ∈ K,
      Real.log (∫ H, ‖(Matrix.scalar (Fin (N : ℕ)) (x : ℂ) - (A N).val - finiteGUE N s H).det‖ ^ 2
        ∂gaussianHermitianLaw (N : ℕ)) / (2 * (N : ℝ)) - logPotential μ (x : ℂ) ≤ ε := by
  obtain ⟨ν, hνadd, hνdensity, hνmean⟩ := exists_meanDeformedGUE_semicircleAddition s hs A μ₀ M hM hweak
  have hνeq : (ν : Measure ℝ) = μ := SemicircleAddition.probability_unique hνadd hadd
  rw [hνeq] at hνdensity hνmean
  have hMsq (N : Size) : operatorNorm N (A N).val ^ 2 ≤ M ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hM N))).mpr (hM N)
  exact eventually_log_integral_det_sq_le_of_mean_limit A s hs (M ^ 2) hMsq μ hadd.2.1
    (1 / (Real.pi * Real.sqrt s)) (by positivity) hνdensity hνmean K hK ε hε

/-- Unconditional source Lemma 5.2 witness, with the exact one-sided eventual
formulation of Eq. (48) on every compact real interval (indeed every compact real set). -/
theorem exists_semicircleAddition_eventually_log_integral_det_sq_le
    (s : ℝ) (hs : 0 < s) (A : ∀ N : Size, Hermitian (N : ℕ))
    (μ₀ : ProbabilityMeasure ℝ) (M : ℝ) (hM : ∀ N, operatorNorm N (A N).val ≤ M)
    (hweak : Weakly atTop (fun N => eigenvalueMeasure N (A N).val)
      ((μ₀ : Measure ℝ).map Complex.ofReal)) :
    ∃ μ : ProbabilityMeasure ℝ,
      SemicircleAddition (μ₀ : Measure ℝ) s (μ : Measure ℝ) ∧
      ∀ (K : Set ℝ), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N : Size in atTop, ∀ x ∈ K,
          Real.log (∫ H, ‖(Matrix.scalar (Fin (N : ℕ)) (x : ℂ) - (A N).val - finiteGUE N s H).det‖ ^ 2
            ∂gaussianHermitianLaw (N : ℕ)) / (2 * (N : ℝ)) - logPotential (μ : Measure ℝ) (x : ℂ) ≤ ε := by
  obtain ⟨μ, hadd, hμdensity, hμmean⟩ := exists_meanDeformedGUE_semicircleAddition s hs A μ₀ M hM hweak
  refine ⟨μ, hadd, ?_⟩
  intro K hK ε hε
  have hMsq (N : Size) : operatorNorm N (A N).val ^ 2 ≤ M ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hM N))).mpr (hM N)
  exact eventually_log_integral_det_sq_le_of_mean_limit A s hs (M ^ 2) hMsq μ hadd.2.1
    (1 / (Real.pi * Real.sqrt s)) (by positivity) hμdensity hμmean K hK ε hε

end HeatFlow
