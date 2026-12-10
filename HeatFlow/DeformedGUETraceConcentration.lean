module

public import HeatFlow.GaussianLipschitzConcentration
public import HeatFlow.MeanHermitianResolvent
public import HeatFlow.GaussianHermitian
public import Mathlib.Analysis.PSeries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sharp Gaussian-coordinate control of normalized deformed-GUE spectral traces.
The generic Gaussian concentration proposition remains an explicit input. -/

@[expose] public section
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory Filter Set
open OV.MatrixModel
open scoped NNReal ENNReal Topology

namespace HeatFlow

/-- Actual normalized empirical scalar spectral trace of the canonical deformed GUE. -/
def deformedGUEEmpiricalTrace (N : Size) (A : Hermitian (N:ℕ)) (s : ℝ)
    (f : ℝ → ℝ) (H : Hermitian (N:ℕ)) : ℝ :=
  (N:ℝ)⁻¹ * ∑ i : Fin (N:ℕ), f ((eigenvalues (deformedFiniteGUE N A s H)).x i)

/-- The same normalized trace on the raw standard Gaussian coordinates of the pinned OV law. -/
def deformedGUEEmpiricalTraceCoordinates (N : Size) (A : Hermitian (N:ℕ)) (s : ℝ)
    (f : ℝ → ℝ) (v : EuclideanSpace ℂ (Fin (N:ℕ) × Fin (N:ℕ))) : ℝ :=
  deformedGUEEmpiricalTrace N A s f (hermitianPart (matrixOfVector v))

private theorem deformedGUE_coordinate_energy_sub_le (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (hs : 0 ≤ s) (v w : EuclideanSpace ℂ (Fin (N:ℕ) × Fin (N:ℕ))) :
    matrixHSEnergy ((deformedFiniteGUE N A s (hermitianPart (matrixOfVector v))).val -
      (deformedFiniteGUE N A s (hermitianPart (matrixOfVector w))).val) ≤
      (s/(N:ℝ))*‖v-w‖^2 := by
  have hd : (deformedFiniteGUE N A s (hermitianPart (matrixOfVector v))).val -
      (deformedFiniteGUE N A s (hermitianPart (matrixOfVector w))).val =
      (Real.sqrt (s/(N:ℝ)):ℂ) • (hermitianPart (matrixOfVector (v-w))).val := by
    ext i j
    simp only [deformedFiniteGUE, finiteGUE, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hermitianPart, Matrix.star_apply,
      matrixOfVector, PiLp.sub_apply, star_sub]
    ring
  rw [hd, matrixHSEnergy]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    ← pow_two, Real.sq_sqrt (div_nonneg hs (Nat.cast_nonneg _)), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((matrixHSEnergy_hermitianPart_le (matrixOfVector (v-w))).trans_eq
      (matrixHSEnergy_matrixOfVector (v-w))) (div_nonneg hs (Nat.cast_nonneg _))

/-- Sharp normalized empirical trace bound in Gaussian Euclidean coordinates. -/
theorem deformedGUEEmpiricalTraceCoordinates_lipschitz_sq (N : Size)
    (A : Hermitian (N:ℕ)) (s : ℝ) (hs : 0 ≤ s) (L : ℝ≥0)
    (f : ℝ → ℝ) (hf : LipschitzWith L f)
    (v w : EuclideanSpace ℂ (Fin (N:ℕ) × Fin (N:ℕ))) :
    (deformedGUEEmpiricalTraceCoordinates N A s f v -
      deformedGUEEmpiricalTraceCoordinates N A s f w)^2 ≤
        (L:ℝ)^2*s/(N:ℝ)^2*‖v-w‖^2 := by
  let B := deformedFiniteGUE N A s (hermitianPart (matrixOfVector v))
  let C := deformedFiniteGUE N A s (hermitianPart (matrixOfVector w))
  have h := sum_eigenvalues_lipschitz_sq B C L f hf
  rw [sum_eigenvalues_eq_ordered, sum_eigenvalues_eq_ordered] at h
  have he := deformedGUE_coordinate_energy_sub_le N A s hs v w
  have hh := h.trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg (L:ℝ))))
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  have hmul := mul_le_mul_of_nonneg_left hh (sq_nonneg ((N:ℝ)⁻¹))
  change ((N:ℝ)⁻¹*(∑ i : Fin (N:ℕ), f ((eigenvalues B).x i)) -
    (N:ℝ)⁻¹*(∑ i : Fin (N:ℕ), f ((eigenvalues C).x i)))^2 ≤ _
  convert hmul using 1 <;> field_simp

/-- The scalar Lipschitz constant is exactly `L sqrt(s)/N`. No boundedness assumption is needed. -/
theorem deformedGUEEmpiricalTraceCoordinates_lipschitz (N : Size)
    (A : Hermitian (N:ℕ)) (s : ℝ) (hs : 0 ≤ s) (L : ℝ≥0)
    (f : ℝ → ℝ) (hf : LipschitzWith L f) :
    LipschitzWith ⟨(L:ℝ)*Real.sqrt s/(N:ℝ), by positivity⟩
      (deformedGUEEmpiricalTraceCoordinates N A s f) := by
  have hN : (0:ℝ) < N := by exact_mod_cast N.pos
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro v w
  change |deformedGUEEmpiricalTraceCoordinates N A s f v -
    deformedGUEEmpiricalTraceCoordinates N A s f w| ≤ ((L:ℝ)*Real.sqrt s/(N:ℝ))*dist v w
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  have hh := deformedGUEEmpiricalTraceCoordinates_lipschitz_sq N A s hs L f hf v w
  convert hh using 1
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hs]

/-- A convenient quantitative first absolute moment from the actual sub-Gaussian MGF.
The bound also covers the zero Lipschitz constant. -/
theorem integral_abs_le_of_subgaussian_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (a : ℝ≥0) (h : HasSubgaussianMGF X (a^2) μ) :
    (∫ ω, |X ω| ∂μ) ≤ 2*Real.exp (1/2:ℝ)*(a:ℝ) := by
  by_cases ha : a = 0
  · subst a
    have hzero : HasSubgaussianMGF X 0 μ := by simpa only [zero_pow (by decide : 2 ≠ 0)] using h
    have hz : X =ᵐ[μ] (0 : Ω → ℝ) := hzero.ae_eq_zero_of_hasSubgaussianMGF_zero
    have he : (fun ω => |X ω|) =ᵐ[μ] (fun _ => (0:ℝ)) := hz.mono (fun ω hω => by simp only [hω, Pi.zero_apply, abs_zero])
    rw [integral_congr_ae he]
    simp
  have hap : (0:ℝ) < a := by exact_mod_cast (pos_iff_ne_zero.mpr ha)
  have hi : Integrable (fun ω => Real.exp ((a:ℝ)⁻¹*X ω) +
      Real.exp (-(a:ℝ)⁻¹*X ω)) μ :=
    (h.integrable_exp_mul _).add (h.integrable_exp_mul _)
  have hp (ω) : |X ω| ≤ (a:ℝ)*(Real.exp ((a:ℝ)⁻¹*X ω) + Real.exp (-(a:ℝ)⁻¹*X ω)) := by
    have hpos := Real.add_one_le_exp ((a:ℝ)⁻¹*X ω)
    have hneg := Real.add_one_le_exp (-(a:ℝ)⁻¹*X ω)
    have hp := mul_le_mul_of_nonneg_left hpos hap.le
    have hn := mul_le_mul_of_nonneg_left hneg hap.le
    simp only [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hap.ne', one_mul] at hp
    simp only [mul_add, mul_one, mul_neg, ← mul_assoc, mul_inv_cancel₀ hap.ne', one_mul,
      neg_mul] at hn
    simp only [neg_mul]
    apply abs_le.mpr
    constructor <;> nlinarith [Real.exp_pos ((a:ℝ)⁻¹*X ω), Real.exp_pos (-((a:ℝ)⁻¹*X ω))]
  have hh := integral_mono h.integrable.abs (hi.const_mul (a:ℝ)) hp
  rw [integral_const_mul, integral_add (h.integrable_exp_mul _) (h.integrable_exp_mul _)] at hh
  have hplus := h.mgf_le ((a:ℝ)⁻¹)
  have hminus := h.mgf_le (-(a:ℝ)⁻¹)
  have heplus : (a:ℝ)^2*((a:ℝ)⁻¹)^2/2 = (1/2:ℝ) := by field_simp
  have heminus : (a:ℝ)^2*(-(a:ℝ)⁻¹)^2/2 = (1/2:ℝ) := by rw [neg_sq]; exact heplus
  change (∫ ω, Real.exp ((a:ℝ)⁻¹*X ω) ∂μ) ≤ Real.exp ((a:ℝ)^2*((a:ℝ)⁻¹)^2/2) at hplus
  change (∫ ω, Real.exp (-(a:ℝ)⁻¹*X ω) ∂μ) ≤ Real.exp ((a:ℝ)^2*(-(a:ℝ)⁻¹)^2/2) at hminus
  rw [heplus] at hplus
  rw [heminus] at hminus
  nlinarith

/-- Continuous scalar tests give actual continuous spectral traces on the Hermitian sample space. -/
theorem continuous_deformedGUEEmpiricalTrace (N : Size) (A : Hermitian (N:ℕ)) (s : ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) : Continuous (deformedGUEEmpiricalTrace N A s f) := by
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  exact hf.comp (((OV.Tuple.continuous_entry i).comp (continuous_eigenvalues (N:ℕ))).comp
    (continuous_deformedFiniteGUE N A s))

/-- The actual spectral trace expectation is the expectation in the pinned Gaussian coordinates. -/
theorem integral_deformedGUEEmpiricalTrace_eq_coordinates (N : Size)
    (A : Hermitian (N:ℕ)) (s : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ H, deformedGUEEmpiricalTrace N A s f H ∂gaussianHermitianLaw (N:ℕ)) =
      ∫ v : EuclideanSpace ℂ (Fin (N:ℕ) × Fin (N:ℕ)),
        deformedGUEEmpiricalTraceCoordinates N A s f v ∂stdGaussian _ := by
  have hm : Measurable (fun v : EuclideanSpace ℂ (Fin (N:ℕ) × Fin (N:ℕ)) =>
      hermitianPart (matrixOfVector v)) := (measurable_hermitianPart _).comp (measurable_matrixOfVector _)
  rw [gaussianHermitianLaw_eq_map_stdGaussian,
    integral_map hm.aemeasurable
      (continuous_deformedGUEEmpiricalTrace N A s f hf).aestronglyMeasurable]
  rfl

/-- Lipschitz spectral traces are intrinsically integrable under the actual canonical law. -/
theorem integrable_deformedGUEEmpiricalTrace (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (hs : 0 ≤ s) (L : ℝ≥0) (f : ℝ → ℝ) (hf : LipschitzWith L f) :
    Integrable (deformedGUEEmpiricalTrace N A s f) (gaussianHermitianLaw (N:ℕ)) := by
  have hm : Measurable (fun v : EuclideanSpace ℂ (Fin (N:ℕ) × Fin (N:ℕ)) =>
      hermitianPart (matrixOfVector v)) := (measurable_hermitianPart _).comp (measurable_matrixOfVector _)
  rw [gaussianHermitianLaw_eq_map_stdGaussian,
    integrable_map_measure (continuous_deformedGUEEmpiricalTrace N A s f hf.continuous).aestronglyMeasurable
      hm.aemeasurable]
  exact integrable_stdGaussian_lipschitz _ _
    (deformedGUEEmpiricalTraceCoordinates_lipschitz N A s hs L f hf)

/-- Actual centered deformed-GUE normalized traces are sub-Gaussian with variance proxy `L² s/N²`.
The displayed generic concentration proposition is the sole probabilistic input. -/
theorem hasSubgaussianMGF_deformedGUEEmpiricalTrace
    (hGaussian : FiniteGaussianLipschitzConcentration) (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (hs : 0 ≤ s) (L : ℝ≥0) (f : ℝ → ℝ) (hf : LipschitzWith L f) :
    HasSubgaussianMGF
      (fun H => deformedGUEEmpiricalTrace N A s f H -
        ∫ K, deformedGUEEmpiricalTrace N A s f K ∂gaussianHermitianLaw (N:ℕ))
      ((⟨(L:ℝ)*Real.sqrt s/(N:ℝ), by positivity⟩ : ℝ≥0)^2)
      (gaussianHermitianLaw (N:ℕ)) := by
  let a : ℝ≥0 := ⟨(L:ℝ)*Real.sqrt s/(N:ℝ), by positivity⟩
  let F := deformedGUEEmpiricalTraceCoordinates N A s f
  let g := deformedGUEEmpiricalTrace N A s f
  let Φ := fun v : EuclideanSpace ℂ (Fin (N:ℕ) × Fin (N:ℕ)) =>
    hermitianPart (matrixOfVector v)
  have hm : Measurable Φ := (measurable_hermitianPart _).comp (measurable_matrixOfVector _)
  have hg : Continuous g := continuous_deformedGUEEmpiricalTrace N A s f hf.continuous
  have hF : Continuous F := (deformedGUEEmpiricalTraceCoordinates_lipschitz N A s hs L f hf).continuous
  have hcenter : (∫ v, F v ∂stdGaussian _) = ∫ H, g H ∂gaussianHermitianLaw (N:ℕ) :=
    (integral_deformedGUEEmpiricalTrace_eq_coordinates N A s f hf.continuous).symm
  have hsub := hGaussian _ a F (deformedGUEEmpiricalTraceCoordinates_lipschitz N A s hs L f hf)
  have hid : IdentDistrib (fun v => F v - ∫ u, F u ∂stdGaussian _)
      (fun H => g H - ∫ K, g K ∂gaussianHermitianLaw (N:ℕ))
      (stdGaussian _) (gaussianHermitianLaw (N:ℕ)) := by
    refine ⟨(hF.sub continuous_const).measurable.aemeasurable,
      (hg.sub continuous_const).measurable.aemeasurable, ?_⟩
    have hgm : Measurable (fun H => g H - ∫ K, g K ∂gaussianHermitianLaw (N:ℕ)) :=
      (hg.sub continuous_const).measurable
    calc
      _ = (stdGaussian _).map ((fun H => g H - ∫ K, g K ∂gaussianHermitianLaw (N:ℕ)) ∘ Φ) := by
        apply congrArg (fun h => (stdGaussian _).map h)
        funext v
        change F v - _ = g (Φ v) - _
        rw [hcenter]
        rfl
      _ = ((stdGaussian _).map Φ).map (fun H => g H - ∫ K, g K ∂gaussianHermitianLaw (N:ℕ)) :=
        (Measure.map_map hgm hm).symm
      _ = _ := by rw [gaussianHermitianLaw_eq_map_stdGaussian]
  exact hsub.congr_identDistrib hid

/-- A dimension-explicit first absolute fluctuation bound for actual real scalar spectral traces. -/
theorem integral_abs_centered_deformedGUEEmpiricalTrace_le
    (hGaussian : FiniteGaussianLipschitzConcentration) (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (hs : 0 ≤ s) (L : ℝ≥0) (f : ℝ → ℝ) (hf : LipschitzWith L f) :
    (∫ H, |deformedGUEEmpiricalTrace N A s f H -
      ∫ K, deformedGUEEmpiricalTrace N A s f K ∂gaussianHermitianLaw (N:ℕ)|
        ∂gaussianHermitianLaw (N:ℕ)) ≤
      2*Real.exp (1/2:ℝ)*(L:ℝ)*Real.sqrt s/(N:ℝ) := by
  have hh := integral_abs_le_of_subgaussian_sq _
    (⟨(L:ℝ)*Real.sqrt s/(N:ℝ), by positivity⟩ : ℝ≥0)
    (hasSubgaussianMGF_deformedGUEEmpiricalTrace hGaussian N A s hs L f hf)
  exact hh.trans_eq (by
    change 2*Real.exp (1/2:ℝ)*((L:ℝ)*Real.sqrt s/(N:ℝ)) = _
    ring)

/-- The literal normalized complex resolvent trace of the canonical deformed GUE. -/
def deformedGUENormalizedResolventTrace (N : Size) (A : Hermitian (N:ℕ)) (s : ℝ)
    (z : ℂ) (H : Hermitian (N:ℕ)) : ℂ :=
  Matrix.trace (matrixResolvent N z (A.val + finiteGUE N s H))/(N:ℂ)

/-- Spectral representation of the actual normalized matrix resolvent trace. -/
theorem deformedGUENormalizedResolventTrace_eq_sum (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (z : ℂ) (hz : 0 < z.im) (H : Hermitian (N:ℕ)) :
    deformedGUENormalizedResolventTrace N A s z H =
      (∑ i : Fin (N:ℕ), (z-((eigenvalues (deformedFiniteGUE N A s H)).x i:ℂ))⁻¹)/(N:ℂ) := by
  change Matrix.trace (matrixResolvent N z (deformedFiniteGUE N A s H).val)/(N:ℂ) = _
  rw [trace_matrixResolvent_eq_sum N _ (deformedFiniteGUE N A s H).property z hz,
    OV.MatrixModel.sum_eigenvalues (deformedFiniteGUE N A s H) (fun x : ℝ => (z-(x:ℂ))⁻¹)]

/-- Resolvent spectral traces are continuous on the actual Hermitian sample space. -/
theorem continuous_deformedGUENormalizedResolventTrace (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (z : ℂ) (hz : 0 < z.im) : Continuous (deformedGUENormalizedResolventTrace N A s z) := by
  have he : deformedGUENormalizedResolventTrace N A s z =
      (fun H => (∑ i : Fin (N:ℕ), (z-((eigenvalues (deformedFiniteGUE N A s H)).x i:ℂ))⁻¹)/(N:ℂ)) :=
    funext (deformedGUENormalizedResolventTrace_eq_sum N A s z hz)
  rw [he]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  exact (lipschitzWith_inv_sub_ofReal z hz).continuous.comp
    (((OV.Tuple.continuous_entry i).comp (continuous_eigenvalues (N:ℕ))).comp
      (continuous_deformedFiniteGUE N A s))

/-- The normalized trace is bounded by the reciprocal spectral height. -/
theorem norm_deformedGUENormalizedResolventTrace_le (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (z : ℂ) (hz : 0 < z.im) (H : Hermitian (N:ℕ)) :
    ‖deformedGUENormalizedResolventTrace N A s z H‖ ≤ z.im⁻¹ := by
  rw [deformedGUENormalizedResolventTrace_eq_sum N A s z hz, norm_div,
    show (N:ℂ) = ((N:ℝ):ℂ) by norm_cast, Complex.norm_real,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hN : (0:ℝ) < N := by exact_mod_cast N.pos
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ ∑ i : Fin (N:ℕ), ‖(z-((eigenvalues (deformedFiniteGUE N A s H)).x i:ℂ))⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (N:ℕ), z.im⁻¹ := Finset.sum_le_sum (fun i _ => norm_inv_sub_ofReal_le z hz _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The actual complex resolvent trace is intrinsically integrable. -/
theorem integrable_deformedGUENormalizedResolventTrace (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (z : ℂ) (hz : 0 < z.im) :
    Integrable (deformedGUENormalizedResolventTrace N A s z) (gaussianHermitianLaw (N:ℕ)) :=
  (integrable_const (z.im⁻¹)).mono'
    (continuous_deformedGUENormalizedResolventTrace N A s z hz).aestronglyMeasurable
    (ae_of_all _ (norm_deformedGUENormalizedResolventTrace_le N A s z hz))

/-- Its expectation is exactly the Cauchy transform of the actual canonical mean law. -/
theorem integral_deformedGUENormalizedResolventTrace_eq_cauchyTransform
    (N : Size) (A : Hermitian (N:ℕ)) (s : ℝ) (z : ℂ) (hz : 0 < z.im) :
    (∫ H, deformedGUENormalizedResolventTrace N A s z H ∂gaussianHermitianLaw (N:ℕ)) =
      cauchyTransform (meanDeformedGUELaw N s A : Measure ℝ) z :=
  (cauchyTransform_meanDeformedGUELaw_eq_trace N s A z hz).symm

private theorem deformedGUENormalizedResolventTrace_re (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (z : ℂ) (hz : 0 < z.im) :
    (fun H => (deformedGUENormalizedResolventTrace N A s z H).re) =
      deformedGUEEmpiricalTrace N A s (fun x => ((z-(x:ℂ))⁻¹).re) := by
  funext H
  rw [deformedGUENormalizedResolventTrace_eq_sum N A s z hz,
    show (N:ℂ) = ((N:ℝ):ℂ) by norm_cast, Complex.div_ofReal_re, Complex.re_sum]
  change _ = (N:ℝ)⁻¹*(∑ i : Fin (N:ℕ), _)
  ring

private theorem deformedGUENormalizedResolventTrace_im (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (z : ℂ) (hz : 0 < z.im) :
    (fun H => (deformedGUENormalizedResolventTrace N A s z H).im) =
      deformedGUEEmpiricalTrace N A s (fun x => ((z-(x:ℂ))⁻¹).im) := by
  funext H
  rw [deformedGUENormalizedResolventTrace_eq_sum N A s z hz,
    show (N:ℂ) = ((N:ℝ):ℂ) by norm_cast, Complex.div_ofReal_im, Complex.im_sum]
  change _ = (N:ℝ)⁻¹*(∑ i : Fin (N:ℕ), _)
  ring

/-- Quantitative `O(1/N)` fluctuations of the actual complex normalized resolvent trace.
The only concentration assumption is the displayed generic finite-Gaussian proposition. -/
theorem integral_norm_centered_deformedGUENormalizedResolventTrace_le
    (hGaussian : FiniteGaussianLipschitzConcentration) (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (hs : 0 ≤ s) (z : ℂ) (hz : 0 < z.im) :
    (∫ H, ‖deformedGUENormalizedResolventTrace N A s z H -
      ∫ K, deformedGUENormalizedResolventTrace N A s z K ∂gaussianHermitianLaw (N:ℕ)‖
        ∂gaussianHermitianLaw (N:ℕ)) ≤
      4*Real.exp (1/2:ℝ)*Real.sqrt s/((N:ℝ)*z.im^2) := by
  let g := deformedGUENormalizedResolventTrace N A s z
  let μ := gaussianHermitianLaw (N:ℕ)
  let L : ℝ≥0 := ⟨z.im⁻¹^2, by positivity⟩
  have hlipRe : LipschitzWith L (fun x : ℝ => ((z-(x:ℂ))⁻¹).re) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := (lipschitzWith_inv_sub_ofReal z hz).dist_le_mul x y
    rw [dist_eq_norm] at hh
    change ‖(z-(x:ℂ))⁻¹-(z-(y:ℂ))⁻¹‖ ≤ (L:ℝ)*dist x y at hh
    have hr := Complex.abs_re_le_norm ((z-(x:ℂ))⁻¹-(z-(y:ℂ))⁻¹)
    change |((z-(x:ℂ))⁻¹).re-((z-(y:ℂ))⁻¹).re| ≤ _
    have hr' : |((z-(x:ℂ))⁻¹).re-((z-(y:ℂ))⁻¹).re| ≤
        ‖(z-(x:ℂ))⁻¹-(z-(y:ℂ))⁻¹‖ := by simpa only [Complex.sub_re] using hr
    exact hr'.trans hh
  have hlipIm : LipschitzWith L (fun x : ℝ => ((z-(x:ℂ))⁻¹).im) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := (lipschitzWith_inv_sub_ofReal z hz).dist_le_mul x y
    rw [dist_eq_norm] at hh
    change ‖(z-(x:ℂ))⁻¹-(z-(y:ℂ))⁻¹‖ ≤ (L:ℝ)*dist x y at hh
    have hr := Complex.abs_im_le_norm ((z-(x:ℂ))⁻¹-(z-(y:ℂ))⁻¹)
    change |((z-(x:ℂ))⁻¹).im-((z-(y:ℂ))⁻¹).im| ≤ _
    have hr' : |((z-(x:ℂ))⁻¹).im-((z-(y:ℂ))⁻¹).im| ≤
        ‖(z-(x:ℂ))⁻¹-(z-(y:ℂ))⁻¹‖ := by simpa only [Complex.sub_im] using hr
    exact hr'.trans hh
  have hre := integral_abs_centered_deformedGUEEmpiricalTrace_le hGaussian N A s hs L _ hlipRe
  have him := integral_abs_centered_deformedGUEEmpiricalTrace_le hGaussian N A s hs L _ hlipIm
  rw [← deformedGUENormalizedResolventTrace_re N A s z hz] at hre
  rw [← deformedGUENormalizedResolventTrace_im N A s z hz] at him
  have hi : Integrable g μ := integrable_deformedGUENormalizedResolventTrace N A s z hz
  have hRe : (∫ H, g H ∂μ).re = ∫ H, (g H).re ∂μ := (Complex.reCLM.integral_comp_comm hi).symm
  have hIm : (∫ H, g H ∂μ).im = ∫ H, (g H).im ∂μ := (Complex.imCLM.integral_comp_comm hi).symm
  change (∫ H, |(g H).re-∫ K, (g K).re ∂μ| ∂μ) ≤ _ at hre
  change (∫ H, |(g H).im-∫ K, (g K).im ∂μ| ∂μ) ≤ _ at him
  rw [← hRe] at hre
  rw [← hIm] at him
  have hc : Integrable (fun H => g H-∫ K, g K ∂μ) μ := hi.sub (integrable_const _)
  have hm := integral_mono hc.norm (hc.re.abs.add hc.im.abs)
    (fun H => Complex.norm_le_abs_re_add_abs_im (g H-∫ K, g K ∂μ))
  have hri : Integrable (fun H => |(g H-∫ K, g K ∂μ).re|) μ := hc.re.abs
  have hii : Integrable (fun H => |(g H-∫ K, g K ∂μ).im|) μ := hc.im.abs
  change (∫ H, ‖g H-∫ K, g K ∂μ‖ ∂μ) ≤
    ∫ H, |(g H-∫ K, g K ∂μ).re|+|(g H-∫ K, g K ∂μ).im| ∂μ at hm
  rw [integral_add hri hii] at hm
  simp only [Complex.sub_re, Complex.sub_im] at hm
  have hsum := hm.trans (add_le_add hre him)
  change (∫ H, ‖g H-∫ K, g K ∂μ‖ ∂μ) ≤ _
  exact hsum.trans_eq (by
    change 2*Real.exp (1/2:ℝ)*(z.im⁻¹^2)*Real.sqrt s/(N:ℝ) +
      2*Real.exp (1/2:ℝ)*(z.im⁻¹^2)*Real.sqrt s/(N:ℝ) = _
    field_simp
    ring)

/-- The same bound centered at the actual mean-law Cauchy transform. -/
theorem integral_norm_resolvent_sub_meanCauchy_le
    (hGaussian : FiniteGaussianLipschitzConcentration) (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (hs : 0 ≤ s) (z : ℂ) (hz : 0 < z.im) :
    (∫ H, ‖deformedGUENormalizedResolventTrace N A s z H -
      cauchyTransform (meanDeformedGUELaw N s A : Measure ℝ) z‖ ∂gaussianHermitianLaw (N:ℕ)) ≤
      4*Real.exp (1/2:ℝ)*Real.sqrt s/((N:ℝ)*z.im^2) := by
  rw [← integral_deformedGUENormalizedResolventTrace_eq_cauchyTransform N A s z hz]
  exact integral_norm_centered_deformedGUENormalizedResolventTrace_le hGaussian N A s hs z hz

private theorem real_sq_le_exp_add_exp_neg (x : ℝ) :
    x^2 ≤ 2*(Real.exp x + Real.exp (-x)) := by
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 2
  norm_num only [Nat.factorial_two, Nat.cast_ofNat, sq_abs] at h
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at h
    nlinarith [Real.exp_pos (-x)]
  · rw [abs_of_neg (lt_of_not_ge hx)] at h
    nlinarith [Real.exp_pos x]

/-- A quantitative square moment from the actual sub-Gaussian MGF, also at zero parameter. -/
theorem integral_sq_le_of_subgaussian_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (a : ℝ≥0) (h : HasSubgaussianMGF X (a^2) μ) :
    (∫ ω, (X ω)^2 ∂μ) ≤ 4*Real.exp (1/2:ℝ)*(a:ℝ)^2 := by
  by_cases ha : a = 0
  · subst a
    have hz : HasSubgaussianMGF X 0 μ := by simpa only [zero_pow (by decide : 2 ≠ 0)] using h
    have he : (fun ω => (X ω)^2) =ᵐ[μ] (fun _ => (0:ℝ)) :=
      hz.ae_eq_zero_of_hasSubgaussianMGF_zero.mono (fun ω hω => by simp only [hω, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0)])
    rw [integral_congr_ae he]
    simp
  have hap : (0:ℝ) < a := by exact_mod_cast (pos_iff_ne_zero.mpr ha)
  have hsq : Integrable (fun ω => (X ω)^2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (h.memLp 2).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have hi : Integrable (fun ω => Real.exp ((a:ℝ)⁻¹*X ω) + Real.exp (-(a:ℝ)⁻¹*X ω)) μ :=
    (h.integrable_exp_mul (a:ℝ)⁻¹).add (h.integrable_exp_mul (-(a:ℝ)⁻¹))
  have hp (ω) : (X ω)^2 ≤ (2*(a:ℝ)^2)*(Real.exp ((a:ℝ)⁻¹*X ω) +
      Real.exp (-(a:ℝ)⁻¹*X ω)) := by
    have hh := mul_le_mul_of_nonneg_left (real_sq_le_exp_add_exp_neg ((a:ℝ)⁻¹*X ω))
      (sq_nonneg (a:ℝ))
    have he : (a:ℝ)^2*((a:ℝ)⁻¹*X ω)^2 = (X ω)^2 := by field_simp
    rw [he] at hh
    simpa only [neg_mul, mul_assoc, mul_left_comm] using hh
  have hh := integral_mono hsq (hi.const_mul (2*(a:ℝ)^2)) hp
  rw [integral_const_mul, integral_add (h.integrable_exp_mul _) (h.integrable_exp_mul _)] at hh
  have hplus := h.mgf_le ((a:ℝ)⁻¹)
  have hminus := h.mgf_le (-(a:ℝ)⁻¹)
  have heplus : (a:ℝ)^2*((a:ℝ)⁻¹)^2/2 = (1/2:ℝ) := by field_simp
  have heminus : (a:ℝ)^2*(-(a:ℝ)⁻¹)^2/2 = (1/2:ℝ) := by rw [neg_sq]; exact heplus
  change (∫ ω, Real.exp ((a:ℝ)⁻¹*X ω) ∂μ) ≤ Real.exp ((a:ℝ)^2*((a:ℝ)⁻¹)^2/2) at hplus
  change (∫ ω, Real.exp (-(a:ℝ)⁻¹*X ω) ∂μ) ≤ Real.exp ((a:ℝ)^2*(-(a:ℝ)⁻¹)^2/2) at hminus
  rw [heplus] at hplus
  rw [heminus] at hminus
  nlinarith

/-- Sub-Gaussian variables with proxy `C²/N²` vanish almost surely under every coupling. -/
theorem ae_tendsto_zero_of_subgaussian_inv_size
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Size → Ω → ℝ) (C : ℝ≥0)
    (hX : ∀ N, HasSubgaussianMGF (X N) ((C/(N:ℝ≥0))^2) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : Size => X N ω) atTop (𝓝 0) := by
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂P,
      ∀ᶠ N : Size in atTop, |X N ω| < ε := by
    have htail (n : ℕ) : P {ω | ε ≤ |X (Nat.succPNat n) ω|} ≤
        ENNReal.ofReal ((4*Real.exp (1/2:ℝ)*(C:ℝ)^2/ε^2) / ((n+1:ℕ):ℝ)^2) := by
      let N := Nat.succPNat n
      have hs : Integrable (fun ω => (X N ω)^2) P := by
        simpa only [Real.norm_eq_abs, sq_abs] using ((hX N).memLp 2).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
      have hh := mul_meas_ge_le_integral_of_nonneg (ae_of_all P (fun ω => sq_nonneg (X N ω))) hs (ε^2)
      have hset : {ω | ε^2 ≤ (X N ω)^2} = {ω | ε ≤ |X N ω|} := by
        ext ω
        simp only [mem_ofPred_eq]
        rw [← sq_abs (X N ω)]
        exact sq_le_sq₀ hε.le (abs_nonneg _)
      rw [hset] at hh
      have hb := integral_sq_le_of_subgaussian_sq (X N) (C/(N:ℝ≥0)) (hX N)
      rw [← ofReal_measureReal (measure_ne_top P _)]
      apply ENNReal.ofReal_le_ofReal
      change (∫ ω, (X N ω)^2 ∂P) ≤ 4*Real.exp (1/2:ℝ)*((C:ℝ)/(N:ℝ))^2 at hb
      calc
        _ ≤ (∫ ω, (X N ω)^2 ∂P)/ε^2 := (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by nlinarith [hh])
        _ ≤ (4*Real.exp (1/2:ℝ)*((C:ℝ)/(N:ℝ))^2)/ε^2 :=
          div_le_div_of_nonneg_right hb (sq_nonneg ε)
        _ = _ := by
          change (4*Real.exp (1/2:ℝ)*((C:ℝ)/((n+1:ℕ):ℝ))^2)/ε^2 = _
          field_simp

    have hsummable : Summable (fun n : ℕ =>
        (4*Real.exp (1/2:ℝ)*(C:ℝ)^2/ε^2) / ((n+1:ℕ):ℝ)^2) := by
      have hp : Summable (fun n : ℕ => 1/((n+1:ℕ):ℝ)^2) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
      simpa only [mul_one_div] using hp.mul_left (4*Real.exp (1/2:ℝ)*(C:ℝ)^2/ε^2)
    have ht : (∑' n : ℕ, P {ω | ε ≤ |X (Nat.succPNat n) ω|}) ≠ ∞ :=
      ne_top_of_le_ne_top hsummable.tsum_ofReal_ne_top (tsum_le_tsum htail)
    filter_upwards [ae_eventually_notMem ht] with ω hω
    have hh := OrderIso.pnatIsoNat.tendsto_atTop.eventually hω
    filter_upwards [hh] with N hN
    change ¬ε ≤ |X (Nat.succPNat N.natPred) ω| at hN
    rw [PNat.succPNat_natPred] at hN
    exact lt_of_not_ge hN
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ N : Size in atTop,
      |X N ω| < 1/((m:ℝ)+1) :=
    ae_all_iff.mpr (fun m => hsmall _ (by positivity))
  filter_upwards [hall] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω m] with N hN
  simpa only [Real.dist_eq, sub_zero] using hN.trans hm

/-- The actual bounded-test mean identity for the canonical normalized empirical trace. -/
theorem integral_deformedGUEEmpiricalTrace_eq_mean (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (f : BoundedContinuousFunction ℝ ℝ) :
    (∫ H, deformedGUEEmpiricalTrace N A s f H ∂gaussianHermitianLaw (N:ℕ)) =
      ∫ x, f x ∂(meanDeformedGUELaw N s A : Measure ℝ) := by
  calc
    _ = (N:ℝ)⁻¹ * (∫ H, ∑ i : Fin (N:ℕ),
        f ((eigenvalues (deformedGUEHermitian N s A H)).x i) ∂gaussianHermitianLaw (N:ℕ)) := by
      rw [← integral_const_mul]
      rfl
    _ = (N:ℝ)⁻¹ * ((N:ℕ) * ∫ x, f x ∂(meanDeformedGUELaw N s A : Measure ℝ)) := by
      rw [integral_sum_meanDeformedGUELaw N s A f f.continuous.measurable (f.integrable (μ := (meanDeformedGUELaw N s A : Measure ℝ)))]
    _ = _ := by
      have hn : (N:ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- A measurable extension of the Hermitian empirical trace to all complex matrices,
used solely to transport the exact one-size Gaussian matrix laws. -/
def deformedMatrixSpectralTrace (N : Size) (A : Hermitian (N:ℕ))
    (f : ℝ → ℝ) (M : Mat N) : ℝ :=
  (N:ℝ)⁻¹ * ∑ i : Fin (N:ℕ), f ((eigenvalues
    (⟨A.val+(hermitianPart M).val, A.property.add (hermitianPart M).property⟩ : Hermitian (N:ℕ))).x i)

private theorem hermitianPart_val_eq (N : Size) (M : Mat N) (hM : M.IsHermitian) :
    (hermitianPart M).val = M := by
  change (2:ℂ)⁻¹ • (M+star M) = M
  rw [hM.star_eq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem continuous_deformedMatrixSpectralTrace (N : Size) (A : Hermitian (N:ℕ))
    (f : ℝ → ℝ) (hf : Continuous f) : Continuous (deformedMatrixSpectralTrace N A f) := by
  have hB : Continuous (fun M : Mat N =>
      (⟨A.val+(hermitianPart M).val, A.property.add (hermitianPart M).property⟩ : Hermitian (N:ℕ))) := by
    apply Continuous.subtype_mk
    change Continuous (fun M : Mat N => A.val+(2:ℂ)⁻¹ • (M+star M))
    fun_prop
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  exact hf.comp (((OV.Tuple.continuous_entry i).comp (continuous_eigenvalues (N:ℕ))).comp hB)

private theorem deformedMatrixSpectralTrace_finiteGUE (N : Size) (A : Hermitian (N:ℕ))
    (s : ℝ) (f : ℝ → ℝ) (H : Hermitian (N:ℕ)) :
    deformedMatrixSpectralTrace N A f (finiteGUE N s H) = deformedGUEEmpiricalTrace N A s f H := by
  have he : (⟨A.val+(hermitianPart (finiteGUE N s H)).val,
      A.property.add (hermitianPart (finiteGUE N s H)).property⟩ : Hermitian (N:ℕ)) =
      deformedFiniteGUE N A s H := by
    apply Subtype.ext
    change A.val+(hermitianPart (finiteGUE N s H)).val = A.val+finiteGUE N s H
    rw [hermitianPart_val_eq N _ (finiteGUE_isHermitian N s H)]
  change (N:ℝ)⁻¹ * (∑ i : Fin (N:ℕ), f ((eigenvalues _).x i)) = _
  rw [he]
  rfl

/-- On Hermitian samples the extension is literally the empirical measure test. -/
theorem deformedMatrixSpectralTrace_eq_empirical (N : Size) (A : Hermitian (N:ℕ))
    (f : ℝ → ℝ) (M : Mat N) (hM : M.IsHermitian) :
    deformedMatrixSpectralTrace N A f M = ∫ z : ℂ, f z.re ∂eigenvalueMeasure N (A.val+M) := by
  let B : Hermitian (N:ℕ) := ⟨A.val+(hermitianPart M).val, A.property.add (hermitianPart M).property⟩
  have he : B.val = A.val+M := by
    change A.val+(hermitianPart M).val = A.val+M
    rw [hermitianPart_val_eq N M hM]
  have hh := integral_eigenvalueMeasure_eq_ordered N B (fun z : ℂ => f z.re)
  simp only [Complex.ofReal_re] at hh
  rw [he] at hh
  exact hh.symm

/-- The exact one-size matrix marginal transfers the scalar trace law to every Hermitian Gaussian. -/
theorem EllipticGaussian.identDistrib_deformedMatrixSpectralTrace
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size} {s : ℝ} {X : Ω → Mat N}
    (hX : EllipticGaussian P N s (s:ℂ) X) (A : Hermitian (N:ℕ))
    (f : ℝ → ℝ) (hf : Continuous f) :
    IdentDistrib (fun ω => deformedMatrixSpectralTrace N A f (X ω))
      (deformedGUEEmpiricalTrace N A s f) P (gaussianHermitianLaw (N:ℕ)) := by
  let g := deformedMatrixSpectralTrace N A f
  have hg : Measurable g := (continuous_deformedMatrixSpectralTrace N A f hf).measurable
  have hlaw : P.map X = (gaussianHermitianLaw (N:ℕ)).map (finiteGUE N s) :=
    hX.map_eq_finiteGUELaw
  refine ⟨(hg.comp hX.measurable).aemeasurable,
    (continuous_deformedGUEEmpiricalTrace N A s f hf).measurable.aemeasurable, ?_⟩
  calc
    _ = (P.map X).map g := (Measure.map_map hg hX.measurable).symm
    _ = ((gaussianHermitianLaw (N:ℕ)).map (finiteGUE N s)).map g := by rw [hlaw]
    _ = (gaussianHermitianLaw (N:ℕ)).map (g ∘ finiteGUE N s) :=
      Measure.map_map hg (measurable_finiteGUE N s)
    _ = _ := by
      apply congrArg (fun h => (gaussianHermitianLaw (N:ℕ)).map h)
      funext H
      exact deformedMatrixSpectralTrace_finiteGUE N A s f H

/-- Actual bounded Lipschitz empirical traces are centered sub-Gaussian under every marginal coupling. -/
theorem EllipticGaussian.hasSubgaussianMGF_deformedMatrixSpectralTrace
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size} {s : ℝ} {X : Ω → Mat N}
    (hX : EllipticGaussian P N s (s:ℂ) X) (hGaussian : FiniteGaussianLipschitzConcentration)
    (A : Hermitian (N:ℕ)) (L : ℝ≥0) (f : BoundedContinuousFunction ℝ ℝ)
    (hf : LipschitzWith L f) :
    HasSubgaussianMGF (fun ω => deformedMatrixSpectralTrace N A f (X ω) -
        ∫ x, f x ∂(meanDeformedGUELaw N s A : Measure ℝ))
      ((⟨(L:ℝ)*Real.sqrt s/(N:ℝ), by positivity⟩ : ℝ≥0)^2) P := by
  have hh := hasSubgaussianMGF_deformedGUEEmpiricalTrace hGaussian N A s hX.variance_nonneg L f hf
  rw [integral_deformedGUEEmpiricalTrace_eq_mean N A s f] at hh
  have hid := (hX.identDistrib_deformedMatrixSpectralTrace A f f.continuous).symm.comp
    (measurable_id.sub_const (∫ x, f x ∂(meanDeformedGUELaw N s A : Measure ℝ)))
  exact hh.congr_identDistrib hid

/-- Fixed bounded Lipschitz empirical tests converge almost surely to their actual mean tests.
Only one-size Gaussian marginals are used; no independence across sizes is assumed. -/
theorem ae_tendsto_empiricalTrace_sub_mean_of_gaussian_concentration
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : RandomMatrixSequence Ω)
    (s : ℝ) (hX : ∀ N, EllipticGaussian P N s (s:ℂ) (X N))
    (hGaussian : FiniteGaussianLipschitzConcentration)
    (A : ∀ N : Size, Hermitian (N:ℕ)) (L : ℝ≥0) (f : BoundedContinuousFunction ℝ ℝ)
    (hf : LipschitzWith L f) :
    ∀ᵐ ω ∂P, Tendsto (fun N : Size =>
      (∫ z : ℂ, f z.re ∂eigenvalueMeasure N ((A N).val+X N ω)) -
        ∫ x, f x ∂(meanDeformedGUELaw N s (A N) : Measure ℝ)) atTop (𝓝 0) := by
  have := (hX 1).isProbabilityMeasure
  let C : ℝ≥0 := ⟨(L:ℝ)*Real.sqrt s, by positivity⟩
  let Z (N : Size) (ω : Ω) := deformedMatrixSpectralTrace N (A N) f (X N ω) -
    ∫ x, f x ∂(meanDeformedGUELaw N s (A N) : Measure ℝ)
  have hZ : ∀ N, HasSubgaussianMGF (Z N) ((C/(N:ℝ≥0))^2) P := by
    intro N
    have hh := (hX N).hasSubgaussianMGF_deformedMatrixSpectralTrace hGaussian (A N) L f hf
    convert hh using 1
    apply congrArg (fun a : ℝ≥0 => a^2)
    apply Subtype.ext
    rfl
  have hlim := ae_tendsto_zero_of_subgaussian_inv_size P Z C hZ
  have hherm : ∀ᵐ ω ∂P, ∀ N : Size, (X N ω).IsHermitian :=
    ae_all_iff.mpr (fun N => (hX N).ae_isHermitian)
  filter_upwards [hlim, hherm] with ω hω hH
  convert hω using 1
  funext N
  change _ = deformedMatrixSpectralTrace N (A N) f (X N ω) - _
  rw [deformedMatrixSpectralTrace_eq_empirical N (A N) f (X N ω) (hH N)]

end HeatFlow
