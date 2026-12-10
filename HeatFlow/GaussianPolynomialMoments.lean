module

public import OV.GaussianRankOneMoments
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Circular complex Gaussian polynomial moments, the `c = 0` case of
arXiv:2608.05185v2, Eq. (18).

The bundled `OV.GaussianRankOneMoments` module supplies radial moments.
Its `standardComplexGaussian` is the pushforward
of `stdGaussian ℂ` by multiplication by `1 / sqrt 2`, so its real and imaginary
parts are independent centered real Gaussians of variance `1/2`. The imported
radial moments and their integrability are used below; no moment assumptions
are introduced.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open OV.MatrixModel
open scoped ENNReal NNReal

namespace HeatFlow

/-- Rotation invariance of the canonical circular Gaussian of variance one. -/
theorem standardComplexGaussian_rotation (a : Circle) :
    standardComplexGaussian.map (fun z : ℂ => (a : ℂ) * z) = standardComplexGaussian := by
  change standardComplexGaussian.map (rotation a) = standardComplexGaussian
  rw [standardComplexGaussian, Measure.map_map (rotation a).continuous.measurable (by fun_prop)]
  have he : (rotation a) ∘ (fun z : ℂ => (Real.sqrt 2)⁻¹ • z) =
      (fun z : ℂ => (Real.sqrt 2)⁻¹ • z) ∘ (rotation a) := by
    funext z
    exact (rotation a).map_smul _ _
  rw [he, ← Measure.map_map (by fun_prop) (rotation a).continuous.measurable,
    stdGaussian_map]

private theorem monomial_mul_star_self (z : ℂ) (k : ℕ) :
    z ^ k * star (z ^ k) = ((‖z‖ ^ (2 * k) : ℝ) : ℂ) := by
  rw [star_pow, ← mul_pow, Complex.star_def, Complex.mul_conj']
  simp only [Complex.ofReal_pow, ← pow_mul]

/-- The diagonal complex Gaussian monomial moments are factorials. -/
theorem integral_standardComplexGaussian_monomial_self (k : ℕ) :
    (∫ z : ℂ, z ^ k * star (z ^ k) ∂standardComplexGaussian) = (k.factorial : ℂ) := by
  simp_rw [monomial_mul_star_self]
  rw [integral_complex_ofReal, integral_standardComplexGaussian_norm_pow]
  norm_cast

/-- Rotation forces unequal-degree mixed moments to vanish. -/
theorem integral_standardComplexGaussian_monomial_ne (k l : ℕ) (hkl : k ≠ l) :
    (∫ z : ℂ, z ^ k * star (z ^ l) ∂standardComplexGaussian) = 0 := by
  let n := k + l + 1
  have hn : n ≠ 0 := by dsimp [n]; omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  let a : Circle := ⟨ζ, by simpa [Submonoid.unitSphere] using hζ.norm'_eq_one hn⟩
  let M : ℂ := ∫ z : ℂ, z ^ k * star (z ^ l) ∂standardComplexGaussian
  have hrot : M = ((a : ℂ) ^ k * star ((a : ℂ) ^ l)) * M := by
    calc
      M = ∫ z : ℂ, ((a : ℂ) * z) ^ k * star (((a : ℂ) * z) ^ l)
          ∂standardComplexGaussian := by
        rw [← integral_map (φ := fun z : ℂ => (a : ℂ) * z)
          (f := fun z : ℂ => z ^ k * star (z ^ l)) (by fun_prop) (by fun_prop),
          standardComplexGaussian_rotation]
      _ = ∫ z : ℂ, ((a : ℂ) ^ k * star ((a : ℂ) ^ l)) * (z ^ k * star (z ^ l))
          ∂standardComplexGaussian := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [mul_pow, star_mul]
        ring
      _ = _ := integral_const_mul _ _
  by_contra hM
  have hM' : M ≠ 0 := hM
  have hfactor : (a : ℂ) ^ k * star ((a : ℂ) ^ l) = 1 := by
    apply mul_right_cancel₀ hM'
    simpa only [one_mul] using hrot.symm
  have hstar : star ((a : ℂ) ^ l) * (a : ℂ) ^ l = 1 := by
    change (starRingEnd ℂ) ((a : ℂ) ^ l) * (a : ℂ) ^ l = 1
    rw [mul_comm, Complex.mul_conj']
    simp
  have hpow : (a : ℂ) ^ k = (a : ℂ) ^ l := by
    have hh := congrArg (fun z : ℂ => z * (a : ℂ) ^ l) hfactor
    simpa only [mul_assoc, hstar, mul_one, one_mul] using hh
  exact hkl (hζ.pow_inj (by dsimp [n]; omega) (by dsimp [n]; omega) hpow)

/-- Monomials are orthogonal for the canonical circular Gaussian law. -/
theorem integral_standardComplexGaussian_monomial (k l : ℕ) :
    (∫ z : ℂ, z ^ k * star (z ^ l) ∂standardComplexGaussian) =
      if k = l then (k.factorial : ℂ) else 0 := by
  split_ifs with hkl
  · subst l
    exact integral_standardComplexGaussian_monomial_self k
  · exact integral_standardComplexGaussian_monomial_ne k l hkl

/-- The circular Gaussian law with total variance `ρ`, constructed by scaling
an actual Gaussian law by the nonnegative real square root. -/
def circularGaussian (ρ : ℝ≥0) : Measure ℂ :=
  standardComplexGaussian.map (fun z : ℂ => Real.sqrt (ρ : ℝ) • z)

instance circularGaussian_probability (ρ : ℝ≥0) : IsProbabilityMeasure (circularGaussian ρ) := by
  unfold circularGaussian
  infer_instance

@[simp] theorem circularGaussian_zero : circularGaussian 0 = Measure.dirac 0 := by
  rw [circularGaussian]
  simp only [NNReal.coe_zero, Real.sqrt_zero, zero_smul]
  rw [Measure.map_const, measure_univ, one_smul]

@[simp] theorem circularGaussian_one : circularGaussian 1 = standardComplexGaussian := by
  simp [circularGaussian]

/-- The canonical source law is a genuine real Gaussian measure. -/
theorem isGaussian_standardComplexGaussian : IsGaussian standardComplexGaussian := by
  change IsGaussian ((stdGaussian ℂ).map
    ((Real.sqrt 2)⁻¹ • ContinuousLinearMap.id ℝ ℂ))
  infer_instance

instance circularGaussian_isGaussian (ρ : ℝ≥0) : IsGaussian (circularGaussian ρ) := by
  have := isGaussian_standardComplexGaussian
  change IsGaussian (standardComplexGaussian.map
    (Real.sqrt (ρ : ℝ) • ContinuousLinearMap.id ℝ ℂ))
  infer_instance

/-- Every mixed monomial is genuinely integrable, not just assigned a formal integral. -/
theorem integrable_standardComplexGaussian_monomial (k l : ℕ) :
    Integrable (fun z : ℂ => z ^ k * star (z ^ l)) standardComplexGaussian := by
  have h := (integrable_standardComplexGaussian_norm_pow (k + l)).add (integrable_const (1 : ℝ))
  refine h.mono' (by fun_prop) ?_
  filter_upwards [] with z
  simp only [norm_mul, norm_pow, norm_star, ← pow_add]
  change ‖z‖ ^ (k + l) ≤ ‖z‖ ^ (2 * (k + l)) + 1
  have hs := sq_nonneg (‖z‖ ^ (k + l) - 1)
  have hs' := sq_nonneg (‖z‖ ^ (k + l))
  have he : (‖z‖ ^ (k + l)) ^ 2 = ‖z‖ ^ (2 * (k + l)) := by
    rw [← pow_mul, Nat.mul_comm (k + l) 2]
  rw [he] at hs'
  nlinarith

private theorem real_smul_monomial (s : ℝ) (z : ℂ) (k l : ℕ) :
    (s • z) ^ k * star ((s • z) ^ l) =
      ((s : ℂ) ^ k * (s : ℂ) ^ l) * (z ^ k * star (z ^ l)) := by
  have hs : star (s : ℂ) = (s : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.real_smul, mul_pow, star_mul, star_pow, hs]
  ring

theorem integrable_circularGaussian_monomial (ρ : ℝ≥0) (k l : ℕ) :
    Integrable (fun z : ℂ => z ^ k * star (z ^ l)) (circularGaussian ρ) := by
  rw [circularGaussian]
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  have h := (integrable_standardComplexGaussian_monomial k l).const_mul
    ((Real.sqrt (ρ : ℝ) : ℂ) ^ k * (Real.sqrt (ρ : ℝ) : ℂ) ^ l)
  convert h using 1
  funext z
  exact real_smul_monomial _ z k l

/-- Exact scaled circular monomial orthogonality; `ρ = 0` is included. -/
theorem integral_circularGaussian_monomial (ρ : ℝ≥0) (k l : ℕ) :
    (∫ z : ℂ, z ^ k * star (z ^ l) ∂circularGaussian ρ) =
      if k = l then (k.factorial : ℂ) * (ρ : ℂ) ^ k else 0 := by
  rw [circularGaussian, integral_map (by fun_prop) (by fun_prop)]
  have he : (fun z : ℂ => (Real.sqrt (ρ : ℝ) • z) ^ k * star ((Real.sqrt (ρ : ℝ) • z) ^ l)) =
      (fun z : ℂ => ((Real.sqrt (ρ : ℝ) : ℂ) ^ k * (Real.sqrt (ρ : ℝ) : ℂ) ^ l) *
        (z ^ k * star (z ^ l))) := by
    funext z
    exact real_smul_monomial _ z k l
  rw [he, integral_const_mul, integral_standardComplexGaussian_monomial]
  split_ifs with hkl
  · subst l
    rw [← mul_pow, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt ρ.coe_nonneg]
    ring
  · simp

@[simp] theorem integral_circularGaussian_id (ρ : ℝ≥0) :
    (∫ z : ℂ, z ∂circularGaussian ρ) = 0 := by
  simpa using integral_circularGaussian_monomial ρ 1 0

@[simp] theorem integral_circularGaussian_sq (ρ : ℝ≥0) :
    (∫ z : ℂ, z ^ 2 ∂circularGaussian ρ) = 0 := by
  simpa using integral_circularGaussian_monomial ρ 2 0

/-- The variance convention is `E |z|² = ρ`, and the pseudocovariance is zero. -/
@[simp] theorem integral_circularGaussian_norm_sq (ρ : ℝ≥0) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂circularGaussian ρ) = (ρ : ℝ) := by
  have h : (∫ z : ℂ, z * star z ∂circularGaussian ρ) = (ρ : ℂ) := by
    simpa using integral_circularGaussian_monomial ρ 1 1
  have hpoint (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [pow_one, Nat.mul_one] using monomial_mul_star_self z 1
  simp_rw [hpoint] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

end HeatFlow
