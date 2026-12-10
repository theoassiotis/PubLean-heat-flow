module

public import HeatFlow.GUEAdapter
public import HeatFlow.MeanHermitianEigenvalues
public import HeatFlow.WeakMomentConvergence
public import HeatFlow.DeterminantUpperBound
public import OV.HermitianSpectrum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual characteristic-polynomial domination by the continuous regularized
Hermitian trace. Concentration remains a separate explicit input. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open OV.MatrixModel
open scoped Topology ENNReal

namespace HeatFlow

/-- The regularized logarithmic trace, with all eigenvalue multiplicities. -/
def hermitianRegularizedLogTrace {n : ℕ} (T : ℝ) (z : ℂ) (B : Hermitian n) : ℝ :=
  ∑ i : Fin n, regularizedRealLogKernel T z ((eigenvalues B).x i)

theorem exp_hermitianRegularizedLogTrace {n : ℕ} (T : ℝ) (z : ℂ) (B : Hermitian n) :
    Real.exp (hermitianRegularizedLogTrace T z B) =
      ∏ i : Fin n, max ‖z - ((eigenvalues B).x i : ℂ)‖ (Real.exp (-T)) := by
  simp only [hermitianRegularizedLogTrace, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  exact Real.exp_log ((Real.exp_pos (-T)).trans_le (le_max_right _ _))

/-- Spectral factorization gives domination also at zeros of the determinant. -/
theorem norm_charpoly_eval_sq_le_exp_regularizedTrace {n : ℕ}
    (B : Hermitian n) (T : ℝ) (z : ℂ) :
    ‖B.val.charpoly.eval z‖ ^ 2 ≤ Real.exp (2 * hermitianRegularizedLogTrace T z B) := by
  have hnorm : ‖B.val.charpoly.eval z‖ ≤ Real.exp (hermitianRegularizedLogTrace T z B) := by
    rw [OV.MatrixModel.charpoly_eq, Polynomial.eval_prod, norm_prod,
      exp_hermitianRegularizedLogTrace]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => le_max_left _ _)
  calc
    _ ≤ (Real.exp (hermitianRegularizedLogTrace T z B)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = _ := by rw [pow_two, ← Real.exp_add]; congr 1; ring

/-- Adding a fixed Hermitian matrix to the canonical variance-s GUE. -/
def deformedFiniteGUE (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ)
    (H : Hermitian (N : ℕ)) : Hermitian (N : ℕ) :=
  ⟨A.val + finiteGUE N s H, A.property.add (by
    change ((Real.sqrt (s / ((N : ℕ) : ℝ)) : ℂ) • H.val).IsHermitian
    exact H.property.smul (by simp [IsSelfAdjoint]))⟩

theorem continuous_deformedFiniteGUE (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) :
    Continuous (deformedFiniteGUE N A s) := by
  apply Continuous.subtype_mk
  change Continuous (fun H : Hermitian (N : ℕ) => A.val +
    matrixComplexSMulRealCLM N (Real.sqrt (s / ((N : ℕ) : ℝ)) : ℂ) H.val)
  exact continuous_const.add ((matrixComplexSMulRealCLM N _).continuous.comp continuous_subtype_val)

theorem continuous_hermitianRegularizedLogTrace (n : ℕ) (T : ℝ) (z : ℂ) :
    Continuous (@hermitianRegularizedLogTrace n T z) := by
  apply continuous_finsetSum
  intro i _
  exact (regularizedRealLogKernel_lipschitz T z).continuous.comp
    ((OV.Tuple.continuous_entry i).comp (continuous_eigenvalues n))

/-- A polynomial entry-norm envelope for the exponential regularized trace. -/
theorem exp_regularizedTrace_le_entryNormSum_pow {n : ℕ}
    (B : Hermitian n) (T : ℝ) (z : ℂ) :
    Real.exp (2 * hermitianRegularizedLogTrace T z B) ≤
      (‖z‖ + entryNormSum B + Real.exp (-T)) ^ (2 * n) := by
  have hentry : 0 ≤ entryNormSum B := by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hp : Real.exp (hermitianRegularizedLogTrace T z B) ≤
      (‖z‖ + entryNormSum B + Real.exp (-T)) ^ n := by
    rw [exp_hermitianRegularizedLogTrace]
    calc
      _ ≤ ∏ _i : Fin n, (‖z‖ + entryNormSum B + Real.exp (-T)) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact (norm_nonneg _).trans (le_max_left _ _)
        · intro i _
          apply max_le
          · have hn := norm_sub_le z (((eigenvalues B).x i : ℝ) : ℂ)
            rw [Complex.norm_real, Real.norm_eq_abs] at hn
            linarith [ordered_eigenvalue_norm_le B i, Real.exp_pos (-T)]
          · linarith [norm_nonneg z]
      _ = _ := by simp
  calc
    _ = (Real.exp (hermitianRegularizedLogTrace T z B)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    _ ≤ ((‖z‖ + entryNormSum B + Real.exp (-T)) ^ n) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hp 2
    _ = _ := by rw [← pow_mul]; congr 1; omega

/-- All finite entry moments suffice for the actual exponential-trace integrability. -/
theorem integrable_exp_regularizedTrace_of_entry_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {n : ℕ} (B : Ω → Hermitian n) (hB : Measurable B)
    (hentry : ∀ (p : ℝ≥0∞), p ≠ ∞ → ∀ i j, MemLp (fun ω => (B ω).val i j) p P)
    (T : ℝ) (z : ℂ) :
    Integrable (fun ω => Real.exp (2 * hermitianRegularizedLogTrace T z (B ω))) P := by
  have hm : MemLp (fun ω => ‖z‖ + entryNormSum (B ω) + Real.exp (-T))
      (2 * n : ℕ) P := by
    apply MemLp.add _ (memLp_const _)
    apply MemLp.add (memLp_const _) _
    change MemLp (fun ω => ∑ i : Fin n, ∑ j : Fin n, ‖(B ω).val i j‖) _ P
    exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      (hentry ((2 * n : ℕ) : ℝ≥0∞) (by exact ENNReal.natCast_ne_top (2 * n)) i j).norm
  have hi := hm.integrable_norm_pow'
  apply hi.mono'
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_hermitianRegularizedLogTrace n T z))).measurable.comp hB).aestronglyMeasurable
  apply ae_of_all
  intro ω
  change ‖Real.exp (2 * hermitianRegularizedLogTrace T z (B ω))‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (exp_regularizedTrace_le_entryNormSum_pow (B ω) T z).trans
    (by rw [Real.norm_eq_abs, abs_of_nonneg (by
      have he : 0 ≤ entryNormSum (B ω) := Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => norm_nonneg _
      positivity)])

/-- The canonical deformed GUE has all finite complex entry moments. -/
theorem memLp_deformedFiniteGUE_entry (N : Size) (A : Hermitian (N : ℕ))
    (s : ℝ) (hs : 0 ≤ s) (p : ℝ≥0∞) (hp : p ≠ ∞) (i j : Fin (N : ℕ)) :
    MemLp (fun H => (deformedFiniteGUE N A s H).val i j) p (gaussianHermitianLaw (N : ℕ)) := by
  exact (memLp_const (A.val i j)).add ((finiteGUE_elliptic N s hs).memLp_entry p hp i j)

theorem integrable_exp_regularizedTrace_deformedFiniteGUE
    (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s) (T : ℝ) (z : ℂ) :
    Integrable (fun H => Real.exp (2 * hermitianRegularizedLogTrace T z
      (deformedFiniteGUE N A s H))) (gaussianHermitianLaw (N : ℕ)) :=
  integrable_exp_regularizedTrace_of_entry_moments _ _
    (continuous_deformedFiniteGUE N A s).measurable
    (memLp_deformedFiniteGUE_entry N A s hs) T z

/-- The actual squared characteristic-polynomial norm is intrinsically integrable. -/
theorem integrable_norm_charpoly_sq_deformedFiniteGUE
    (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s) (z : ℂ) :
    Integrable (fun H => ‖(deformedFiniteGUE N A s H).val.charpoly.eval z‖ ^ 2)
      (gaussianHermitianLaw (N : ℕ)) := by
  apply (integrable_exp_regularizedTrace_deformedFiniteGUE N A s hs 0 z).mono'
    ((((continuous_charpoly_eval (N : ℕ) z).comp
      (continuous_deformedFiniteGUE N A s)).norm.pow 2).aestronglyMeasurable)
  apply ae_of_all
  intro H
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_charpoly_eval_sq_le_exp_regularizedTrace _ 0 z

/-- The determinant estimate for the literal deformed finite GUE.
The exponential concentration estimate and transport input are displayed hypotheses;
the determinant domination and all integrability are proved above. -/
theorem weighted_charpoly_bound_deformedFiniteGUE_of_exponentialMoment
    (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hK : IsCompact μ.support) (C : ℝ) (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (d : ℝ) (htransport : LipschitzIntegralTransportBound μ ν d)
    (hfirst : Integrable (fun x : ℝ => x) ν) (T : ℝ) (z : ℂ)
    (hExp : (∫ H, Real.exp (2 * hermitianRegularizedLogTrace T z
        (deformedFiniteGUE N A s H)) ∂gaussianHermitianLaw (N : ℕ)) ≤
      Real.exp (2 * ((N : ℕ) : ℝ) * (∫ y, regularizedRealLogKernel T z y ∂ν) +
        2 * s * Real.exp (2 * T))) :
    (∫ H, ‖(deformedFiniteGUE N A s H).val.charpoly.eval z‖ ^ 2 *
      Real.exp (-2 * ((N : ℕ) : ℝ) * logPotential μ z)
        ∂gaussianHermitianLaw (N : ℕ)) ≤
      Real.exp (2 * ((N : ℕ) : ℝ) *
        (Real.exp T * d + 2 * C * Real.exp (-T) + s * Real.exp (2 * T) / ((N : ℕ) : ℝ))) := by
  apply weighted_expectation_bound_of_exponentialMoment
    (gaussianHermitianLaw (N : ℕ))
    (fun H => ‖(deformedFiniteGUE N A s H).val.charpoly.eval z‖ ^ 2)
    (fun H => hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H))
    ((((continuous_charpoly_eval (N : ℕ) z).comp
      (continuous_deformedFiniteGUE N A s)).norm.pow 2).aestronglyMeasurable)
    (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun H => norm_charpoly_eval_sq_le_exp_regularizedTrace _ T z)
    (integrable_exp_regularizedTrace_deformedFiniteGUE N A s hs T z)
    μ ν hK C hC hμ d htransport hfirst N s T z hExp

/-- The weighted determinant quantity from the source, on the literal finite GUE space. -/
def weightedGUECharpolyExpectation (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ)
    (μ : Measure ℝ) (z : ℂ) : ℝ :=
  ∫ H, ‖(deformedFiniteGUE N A s H).val.charpoly.eval z‖ ^ 2 *
    Real.exp (-2 * ((N : ℕ) : ℝ) * logPotential μ z)
      ∂gaussianHermitianLaw (N : ℕ)

/-- Actual determinant reduction with a bound on the actual mean regularized trace.
This form exposes precisely the concentration input needed by the application. -/
theorem weightedGUECharpolyExpectation_le_of_traceBound
    (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s)
    (μ : Measure ℝ) (T δ : ℝ) (z : ℂ)
    (htrace : (∫ H, hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H)
        ∂gaussianHermitianLaw (N : ℕ)) ≤
      ((N : ℕ) : ℝ) * (logPotential μ z + δ))
    (hExp : (∫ H, Real.exp (2 * hermitianRegularizedLogTrace T z
        (deformedFiniteGUE N A s H)) ∂gaussianHermitianLaw (N : ℕ)) ≤
      Real.exp (2 * (∫ H, hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H)
        ∂gaussianHermitianLaw (N : ℕ)) + 2 * s * Real.exp (2 * T))) :
    weightedGUECharpolyExpectation N A s μ z ≤
      Real.exp (2 * ((N : ℕ) : ℝ) * (δ + s * Real.exp (2 * T) / ((N : ℕ) : ℝ))) := by
  have hD := integrable_norm_charpoly_sq_deformedFiniteGUE N A s hs z
  have hE := integrable_exp_regularizedTrace_deformedFiniteGUE N A s hs T z
  have hDE : (∫ H, ‖(deformedFiniteGUE N A s H).val.charpoly.eval z‖ ^ 2
      ∂gaussianHermitianLaw (N : ℕ)) ≤
      ∫ H, Real.exp (2 * hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H))
      ∂gaussianHermitianLaw (N : ℕ) :=
    integral_mono hD hE (fun H => norm_charpoly_eval_sq_le_exp_regularizedTrace _ T z)
  have hn : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  calc
    _ = (∫ H, ‖(deformedFiniteGUE N A s H).val.charpoly.eval z‖ ^ 2
        ∂gaussianHermitianLaw (N : ℕ)) *
        Real.exp (-2 * ((N : ℕ) : ℝ) * logPotential μ z) := integral_mul_const _ _
    _ ≤ Real.exp (2 * (∫ H, hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H)
        ∂gaussianHermitianLaw (N : ℕ)) + 2 * s * Real.exp (2 * T)) *
        Real.exp (-2 * ((N : ℕ) : ℝ) * logPotential μ z) :=
      mul_le_mul_of_nonneg_right (hDE.trans hExp) (Real.exp_pos _).le
    _ = Real.exp (2 * (∫ H, hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H)
        ∂gaussianHermitianLaw (N : ℕ)) + 2 * s * Real.exp (2 * T) -
        2 * ((N : ℕ) : ℝ) * logPotential μ z) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (2 * ((N : ℕ) : ℝ) * δ + 2 * s * Real.exp (2 * T)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by congr 1; field_simp

/-- The actual trace expectation is the integral against the actual mean eigenvalue law. -/
theorem integral_regularizedTrace_deformedFiniteGUE
    (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s) (T : ℝ) (z : ℂ) :
    (∫ H, hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H)
      ∂gaussianHermitianLaw (N : ℕ)) =
      ((N : ℕ) : ℝ) * (∫ y, regularizedRealLogKernel T z y
        ∂(meanDeformedGUELaw N s A : Measure ℝ)) := by
  exact integral_sum_meanDeformedGUELaw N s A (regularizedRealLogKernel T z)
    (regularizedRealLogKernel_lipschitz T z).continuous.measurable
    (integrable_regularizedRealLogKernel_of_firstMoment _
      (integrable_id_meanDeformedGUELaw N s hs A) T z)

/-- The literal GUE determinant estimate from a regularized mean-law error.
No transport distance is required, and the trace concentration hypothesis is explicit. -/
theorem weightedGUECharpolyExpectation_le_of_meanLogError
    (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hK : IsCompact μ.support)
    (C : ℝ) (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (T δ : ℝ) (z : ℂ)
    (hmean : (∫ y, regularizedRealLogKernel T z y
        ∂(meanDeformedGUELaw N s A : Measure ℝ)) ≤
      (∫ y, regularizedRealLogKernel T z y ∂μ) + δ)
    (hExp : (∫ H, Real.exp (2 * hermitianRegularizedLogTrace T z
        (deformedFiniteGUE N A s H)) ∂gaussianHermitianLaw (N : ℕ)) ≤
      Real.exp (2 * (∫ H, hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s H)
        ∂gaussianHermitianLaw (N : ℕ)) + 2 * s * Real.exp (2 * T))) :
    weightedGUECharpolyExpectation N A s μ z ≤
      Real.exp (2 * ((N : ℕ) : ℝ) *
        (δ + 2 * C * Real.exp (-T) + s * Real.exp (2 * T) / ((N : ℕ) : ℝ))) := by
  have : NullSingletonClass μ := nullSingletonClass_of_le_smul_volume μ C hμ
  have hreg : (∫ y, regularizedRealLogKernel T z y ∂μ) = logPotentialCutoff μ T z :=
    (integral_congr_ae (cutoff_eq_regularized_ae μ T z)).symm
  have herror := (logPotentialCutoff_error μ hK C hC hμ T z).2
  apply weightedGUECharpolyExpectation_le_of_traceBound N A s hs μ T
    (δ + 2 * C * Real.exp (-T)) z _ hExp
  rw [integral_regularizedTrace_deformedFiniteGUE N A s hs T z]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [hreg] at hmean
  linarith

/-- Conditional finite-GUE form of the source's uniform subexponential determinant
bound on compact spatial sets. The only random-matrix limit and concentration
inputs are the displayed weak mean-law convergence and actual trace exponential
estimate. Entry moments, logarithmic integrability and determinant domination are
all discharged. -/
theorem eventually_weightedGUECharpolyExpectation_le_exp
    (A : ∀ N : Size, Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s)
    (R : ℝ) (hA : ∀ N, operatorNorm N (A N).val ^ 2 ≤ R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hK : IsCompact μ.support)
    (C : ℝ) (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (hw : Weakly atTop (fun N : Size => (meanDeformedGUELaw N s (A N) : Measure ℝ)) μ)
    (K : Set ℂ) (hcompact : IsCompact K)
    (hExp : ∀ (N : Size) (T : ℝ), 0 ≤ T → ∀ z ∈ K,
      (∫ H, Real.exp (2 * hermitianRegularizedLogTrace T z
          (deformedFiniteGUE N (A N) s H)) ∂gaussianHermitianLaw (N : ℕ)) ≤
        Real.exp (2 * (∫ H, hermitianRegularizedLogTrace T z (deformedFiniteGUE N (A N) s H)
          ∂gaussianHermitianLaw (N : ℕ)) + 2 * s * Real.exp (2 * T)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : Size in atTop, ∀ z ∈ K,
      weightedGUECharpolyExpectation N (A N) s μ z ≤ Real.exp (2 * ((N : ℕ) : ℝ) * ε) := by
  have h2μ : Integrable (fun x : ℝ => x ^ 2) μ := by
    have hh := (continuous_id.pow 2).continuousOn.integrableOn_compact (μ := μ) hK
    have hsupp : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at hh
  have htail : Tendsto (fun T : ℝ => 2 * C * Real.exp (-T)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * C)
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨T, hT, hTε⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htail.eventually (gt_mem_nhds hthird))).exists
  have huniform := hw.tendstoUniformlyOn_integral_regularizedRealLogKernel_of_secondMoment
    (fun N => inferInstance) inferInstance
    (fun N => integrable_sq_meanDeformedGUELaw N s hs (A N)) h2μ
    (max (R + s) (∫ x : ℝ, x ^ 2 ∂μ))
    (fun N => (integral_sq_meanDeformedGUELaw_le N s hs (A N)).trans
      ((show operatorNorm N (A N).val ^ 2 + s ≤ R + s by linarith [hA N]).trans
        (le_max_left _ _)))
    (le_max_right _ _) T K hcompact
  have hmean := (Metric.tendstoUniformlyOn_iff.mp huniform) (ε / 3) hthird
  have hinv : Tendsto (fun N : Size => (((N : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp tendsto_PNat_val_atTop_atTop
  have hrest : Tendsto (fun N : Size => s * Real.exp (2 * T) / ((N : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (s * Real.exp (2 * T))
  filter_upwards [hmean, hrest.eventually (gt_mem_nhds hthird)] with N hN hNrest z hz
  have hlog : (∫ y, regularizedRealLogKernel T z y
        ∂(meanDeformedGUELaw N s (A N) : Measure ℝ)) ≤
      (∫ y, regularizedRealLogKernel T z y ∂μ) + ε / 3 := by
    have hh := hN z hz
    rw [Real.dist_eq] at hh
    have ha := (le_abs_self ((∫ y, regularizedRealLogKernel T z y
      ∂(meanDeformedGUELaw N s (A N) : Measure ℝ)) -
      (∫ y, regularizedRealLogKernel T z y ∂μ)))
    rw [abs_sub_comm] at hh
    linarith
  apply (weightedGUECharpolyExpectation_le_of_meanLogError N (A N) s hs μ hK C hC hμ
    T (ε / 3) z hlog (hExp N T hT z hz)).trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

end HeatFlow
