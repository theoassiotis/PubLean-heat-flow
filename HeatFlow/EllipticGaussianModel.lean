module

public import HeatFlow.GUEAdapter
public import HeatFlow.GaussianAddition
public import HeatFlow.GaussianTransport
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A concrete finite elliptic Gaussian matrix for every admissible covariance pair.
Two independent paper-normalized GUE matrices produce the real and imaginary parts.
A chosen complex square root rotates their real pseudocovariance to `c`.
The construction includes the covariance boundary and zero variance. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open OV.MatrixModel

namespace HeatFlow

/-- A concrete unit phase whose square rotates `‖c‖` to `c`; the zero case uses one. -/
def ellipticPhase (c : ℂ) : ℂ :=
  if c = 0 then 1 else Complex.sqrt (c / (‖c‖ : ℂ))

theorem ellipticPhase_sq (c : ℂ) (hc : c ≠ 0) :
    ellipticPhase c ^ 2 = c / (‖c‖ : ℂ) := by
  rw [ellipticPhase, ite_eq_right hc, Complex.sqrt]
  exact Complex.cpow_nat_inv_pow _ (by decide : 2 ≠ 0)

theorem norm_ellipticPhase (c : ℂ) : ‖ellipticPhase c‖ = 1 := by
  by_cases hc : c = 0
  · simp [ellipticPhase, hc]
  · have hq : ‖c / (‖c‖ : ℂ)‖ = 1 := by
      simp [Complex.norm_real, norm_ne_zero_iff.mpr hc]
    have hh := congrArg norm (ellipticPhase_sq c hc)
    rw [norm_pow, hq] at hh
    nlinarith [norm_nonneg (ellipticPhase c)]

theorem ellipticPhase_sq_mul_norm (c : ℂ) : ellipticPhase c ^ 2 * (‖c‖ : ℂ) = c := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [ellipticPhase_sq c hc]
    exact div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hc)

theorem normSq_ellipticPhase (c : ℂ) : Complex.normSq (ellipticPhase c) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_ellipticPhase]
  norm_num

/-- Coefficient of the first, real GUE component. -/
def ellipticRealCoefficient (s : ℝ) (c : ℂ) : ℝ := Real.sqrt ((s + ‖c‖) / 2)

/-- Coefficient of the second, imaginary GUE component. -/
def ellipticImagCoefficient (s : ℝ) (c : ℂ) : ℝ := Real.sqrt ((s - ‖c‖) / 2)

theorem ellipticCoefficient_sq_add (s : ℝ) (c : ℂ) (hs : 0 ≤ s) (hc : ‖c‖ ≤ s) :
    ellipticRealCoefficient s c ^ 2 + ellipticImagCoefficient s c ^ 2 = s := by
  rw [ellipticRealCoefficient, ellipticImagCoefficient,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

theorem ellipticCoefficient_sq_sub (s : ℝ) (c : ℂ) (hs : 0 ≤ s) (hc : ‖c‖ ≤ s) :
    ellipticRealCoefficient s c ^ 2 - ellipticImagCoefficient s c ^ 2 = ‖c‖ := by
  rw [ellipticRealCoefficient, ellipticImagCoefficient,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

/-- The fixed product probability space supplying two independent normalized GUE matrices. -/
def ellipticGaussianSourceLaw (N : Size) :
    Measure (Hermitian (N : ℕ) × Hermitian (N : ℕ)) :=
  (gaussianHermitianLaw (N : ℕ)).prod (gaussianHermitianLaw (N : ℕ))

instance ellipticGaussianSourceLaw_probability (N : Size) :
    IsProbabilityMeasure (ellipticGaussianSourceLaw N) := by
  unfold ellipticGaussianSourceLaw
  infer_instance

/-- The explicit elliptic Gaussian matrix from two independent normalized GUE copies. -/
def ellipticGaussianMatrix (N : Size) (s : ℝ) (c : ℂ)
    (H : Hermitian (N : ℕ) × Hermitian (N : ℕ)) : Mat N :=
  fun i j => ellipticPhase c *
    ((ellipticRealCoefficient s c : ℂ) * finiteGUE N 1 H.1 i j +
      (Complex.I * (ellipticImagCoefficient s c : ℂ)) * finiteGUE N 1 H.2 i j)

/-- The canonical finite elliptic Gaussian law, defined by an explicit pushforward. -/
def finiteEllipticGaussianLaw (N : Size) (s : ℝ) (c : ℂ) : Measure (Mat N) :=
  (ellipticGaussianSourceLaw N).map (ellipticGaussianMatrix N s c)

theorem measurable_ellipticGaussianMatrix (N : Size) (s : ℝ) (c : ℂ) :
    Measurable (ellipticGaussianMatrix N s c) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact measurable_const.mul
    ((measurable_const.mul ((measurable_finiteGUE N 1).comp measurable_fst).eval_matrix).add
      (measurable_const.mul ((measurable_finiteGUE N 1).comp measurable_snd).eval_matrix))

instance finiteEllipticGaussianLaw_probability (N : Size) (s : ℝ) (c : ℂ) :
    IsProbabilityMeasure (finiteEllipticGaussianLaw N s c) := by
  unfold finiteEllipticGaussianLaw
  infer_instance

/-- The explicit model satisfies the full Gaussian law for every admissible
parameter pair, including the boundary and zero variance. -/
theorem ellipticGaussianMatrix_elliptic (N : Size) (s : ℝ) (c : ℂ)
    (hs : 0 ≤ s) (hc : ‖c‖ ≤ s) :
    EllipticGaussian (ellipticGaussianSourceLaw N) N s c (ellipticGaussianMatrix N s c) := by
  let f : Hermitian (N : ℕ) × Hermitian (N : ℕ) → Mat N := fun H => finiteGUE N 1 H.1
  let g : Hermitian (N : ℕ) × Hermitian (N : ℕ) → Mat N := fun H => finiteGUE N 1 H.2
  have hG := finiteGUE_elliptic N 1 zero_le_one
  have hf : EllipticGaussian (ellipticGaussianSourceLaw N) N 1 1 f :=
    hG.comp_measurePreserving measurePreserving_fst
  have hg : EllipticGaussian (ellipticGaussianSourceLaw N) N 1 1 g :=
    hG.comp_measurePreserving measurePreserving_snd
  have hind : IndepFun f g (ellipticGaussianSourceLaw N) :=
    indepFun_prod (measurable_finiteGUE N 1) (measurable_finiteGUE N 1)
  let a : ℂ := ellipticRealCoefficient s c
  let b : ℂ := Complex.I * (ellipticImagCoefficient s c : ℂ)
  have hind' : IndepFun (fun H i j => a * f H i j) (fun H i j => b * g H i j)
      (ellipticGaussianSourceLaw N) :=
    hind.comp (matrixComplexSMulRealCLM N a).continuous.measurable
      (matrixComplexSMulRealCLM N b).continuous.measurable
  have hsum : Complex.normSq a * 1 + Complex.normSq b * 1 = s := by
    dsimp [a, b]
    simp only [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, mul_one, one_mul]
    simpa only [pow_two] using ellipticCoefficient_sq_add s c hs hc
  have hcov : a ^ 2 * 1 + b ^ 2 * 1 = (‖c‖ : ℂ) := by
    dsimp [a, b]
    simp only [mul_pow, Complex.I_sq, mul_one, neg_one_mul]
    have hh := congrArg Complex.ofReal (ellipticCoefficient_sq_sub s c hs hc)
    push_cast at hh
    simpa only [sub_eq_add_neg] using hh
  have hinner := (hf.smul a).add_of_indep (hg.smul b) hind'
  rw [hsum, hcov] at hinner
  have hmodel := hinner.smul (ellipticPhase c)
  rw [normSq_ellipticPhase, one_mul, ellipticPhase_sq_mul_norm] at hmodel
  exact hmodel

@[simp] theorem finiteEllipticGaussianLaw_zero (N : Size) :
    finiteEllipticGaussianLaw N 0 0 = Measure.dirac 0 := by
  have hf : ellipticGaussianMatrix N 0 0 =
      (fun _ : Hermitian (N : ℕ) × Hermitian (N : ℕ) => (0 : Mat N)) := by
    funext H
    ext i j
    simp [ellipticGaussianMatrix, ellipticRealCoefficient, ellipticImagCoefficient]
  rw [finiteEllipticGaussianLaw, hf, Measure.map_const, measure_univ, one_smul]

/-- Every Gaussian matrix satisfying Eq. (1) has the constructed canonical law.
Admissibility follows from the definition itself. -/
theorem EllipticGaussian.map_eq_finiteEllipticGaussianLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size}
    {s : ℝ} {c : ℂ} {X : Ω → Mat N} (h : EllipticGaussian P N s c X) :
    P.map X = finiteEllipticGaussianLaw N s c :=
  h.map_eq (ellipticGaussianMatrix_elliptic N s c h.variance_nonneg h.norm_covariance_le)

/-- At the real covariance boundary, the model agrees with the checked finite GUE law. -/
theorem finiteEllipticGaussianLaw_real_boundary (N : Size) (s : ℝ) (hs : 0 ≤ s) :
    finiteEllipticGaussianLaw N s (s : ℂ) = finiteGUELaw N s := by
  have hc : ‖(s : ℂ)‖ ≤ s := by simp [Complex.norm_real, abs_of_nonneg hs]
  exact (ellipticGaussianMatrix_elliptic N s (s : ℂ) hs hc).map_eq_finiteGUELaw

end HeatFlow
