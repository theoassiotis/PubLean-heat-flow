module

public import HeatFlow.GaussianInterpolationDerivative
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal InnerProductSpace
namespace HeatFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Riesz vector of the actual real derivative. -/
def gaussianGradient (f : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)

omit [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem inner_gaussianGradient (f : E → ℝ) (x v : E) :
    ⟪gaussianGradient f x, v⟫_ℝ = fderiv ℝ f x v :=
  InnerProductSpace.toDual_symm_apply

omit [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem norm_gaussianGradient (f : E → ℝ) (x : E) :
    ‖gaussianGradient f x‖ = ‖fderiv ℝ f x‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exp_lipschitz_bound (f : E → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f)
    (t : ℝ) (x : E) :
    Real.exp (t * f x) ≤ Real.exp (|t| * ‖f 0‖) * Real.exp ((|t| * (L : ℝ)) * ‖x‖) := by
  have h := hf.dist_le_mul x 0
  simp only [dist_eq_norm, sub_zero] at h
  have hn : |f x| ≤ (L : ℝ) * ‖x‖ + ‖f 0‖ :=
    (norm_le_norm_sub_add (f x) (f 0)).trans (add_le_add h le_rfl)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp := mul_le_mul_of_nonneg_left hn (abs_nonneg t)
  rw [← abs_mul] at hp
  linarith [le_abs_self (t * f x)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivAt_exp_affine (f : E → ℝ) (hf : Differentiable ℝ f)
    (a : E) (b t : ℝ) (x : E) :
    HasFDerivAt (fun y => Real.exp (t * f (a + b • y)))
      ((t * b * Real.exp (t * f (a + b • x))) • fderiv ℝ f (a + b • x)) x := by
  have ha : HasFDerivAt (fun y : E => a + b • y) (b • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).const_smul b).const_add a
  have h := (((hf (a + b • x)).hasFDerivAt.comp x ha).const_mul t).exp
  convert h using 1
  · rfl
  · ext v
    simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    ring

/-- Exact directional Stein identity for the exponential of an affine slice of a smooth Lipschitz function. -/
theorem integral_inner_exp_affine_stdGaussian (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (L : ℝ≥0) (hL : LipschitzWith L f) (a v : E) (b t : ℝ) :
    (∫ y, ⟪v, y⟫_ℝ * Real.exp (t * f (a + b • y)) ∂stdGaussian E) =
      (t * b) * ∫ y, fderiv ℝ f (a + b • y) v *
        Real.exp (t * f (a + b • y)) ∂stdGaussian E := by
  let g (y : E) := Real.exp (t * f (a + b • y))
  let A : ℝ := |t| * (L : ℝ) * |b|
  let C₀ : ℝ := Real.exp (|t| * ‖f 0‖ + |t| * (L : ℝ) * ‖a‖)
  let B : ℝ := |t| * |b| * (L : ℝ)
  let C : ℝ := (1 + B) * C₀
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC₀ : 0 < C₀ := Real.exp_pos _
  have hC : 0 ≤ C := by positivity
  have hg (y : E) : g y ≤ C₀ * Real.exp (A * ‖y‖) := by
    apply (exp_lipschitz_bound f L hL t (a + b • y)).trans
    dsimp [C₀, A]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hn := norm_add_le a (b • y)
    rw [norm_smul, Real.norm_eq_abs] at hn
    have hh := mul_le_mul_of_nonneg_left hn (mul_nonneg (abs_nonneg t) L.coe_nonneg)
    nlinarith
  have hdiff : Differentiable ℝ g := fun y =>
    (hasFDerivAt_exp_affine f (hf.differentiable (by norm_num)) a b t y).differentiableAt
  have hder (y : E) : fderiv ℝ g y = (t * b * g y) • fderiv ℝ f (a + b • y) :=
    (hasFDerivAt_exp_affine f (hf.differentiable (by norm_num)) a b t y).fderiv
  have hbound (y : E) : |g y| ≤ C * Real.exp (A * ‖y‖) := by
    rw [abs_of_pos (Real.exp_pos _)]
    apply (hg y).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    dsimp [C]
    nlinarith
  have hDbound (y : E) : ‖fderiv ℝ g y‖ ≤ C * Real.exp (A * ‖y‖) := by
    rw [hder, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hn := norm_fderiv_le_of_lipschitz ℝ hL (x₀ := a + b • y)
    calc
      _ ≤ (|t| * |b| * g y) * (L : ℝ) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = B * g y := by dsimp [B]; ring
      _ ≤ B * (C₀ * Real.exp (A * ‖y‖)) := mul_le_mul_of_nonneg_left (hg y) hB
      _ ≤ C * Real.exp (A * ‖y‖) := by dsimp [C]; nlinarith [Real.exp_pos (A * ‖y‖)]
  have h := integral_fderiv_apply_stdGaussian_of_exponential_growth g hdiff C A hC hA hbound hDbound v
  rw [← h]
  simp_rw [hder, smul_apply, smul_eq_mul]
  have he (y : E) : (t * b * g y) * fderiv ℝ f (a + b • y) v =
      (t * b) * (fderiv ℝ f (a + b • y) v * g y) := by ring
  simp_rw [he]
  exact integral_const_mul _ _

/-- Every real exponential of a globally Lipschitz Gaussian observable is integrable. -/
theorem integrable_exp_stdGaussian_lipschitz (f : E → ℝ) (L : ℝ≥0)
    (hL : LipschitzWith L f) (t : ℝ) : Integrable (fun x => Real.exp (t * f x)) (stdGaussian E) := by
  apply ((integrable_exp_mul_norm_stdGaussian (|t| * (L : ℝ)) (E := E)).const_mul
    (Real.exp (|t| * ‖f 0‖))).mono' (Real.continuous_exp.comp
      (continuous_const.mul hL.continuous)).aestronglyMeasurable
  filter_upwards with x
  change ‖Real.exp (t * f x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_lipschitz_bound f L hL t x

private theorem integrable_gaussianPair_of_exp_bound (h : E × E → ℝ) (hh : Continuous h)
    (C a b : ℝ) (hb : ∀ p, ‖h p‖ ≤ C * Real.exp (a * ‖p.1‖ + b * ‖p.2‖)) :
    Integrable h ((stdGaussian E).prod (stdGaussian E)) := by
  apply (((integrable_exp_mul_norm_stdGaussian a (E := E)).mul_prod
    (integrable_exp_mul_norm_stdGaussian b (E := E))).const_mul C).mono' hh.aestronglyMeasurable
  filter_upwards with p
  rw [← Real.exp_add]
  exact hb p

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_gaussianPairRotation_fst (θ : ℝ) (p : E × E) :
    ‖(gaussianPairRotation E θ p).1‖ ≤ ‖p.1‖ + ‖p.2‖ := by
  unfold gaussianPairRotation
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianPairRotation_neg_fst (θ : ℝ) (p : E × E) :
    (gaussianPairRotation E (-θ) (gaussianPairRotation E θ p)).1 = p.1 := by
  simp only [gaussianPairRotation, Real.cos_neg, Real.sin_neg]
  calc
    _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • p.1 := by module
    _ = _ := by rw [Real.cos_sq_add_sin_sq, one_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_gaussianPairRotation (θ : ℝ) : Continuous (gaussianPairRotation E θ) := by
  rw [gaussianPairRotation_eq_clm]
  exact (ContinuousLinearMap.rotation θ).continuous

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_gaussianGradient (f : E → ℝ) (hf : ContDiff ℝ 1 f) :
    Continuous (gaussianGradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv (by norm_num))

/-- Rotated directional Stein identity for the actual Gaussian interpolation derivative.
It requires only C¹ and a global Lipschitz constant, with no Hessian assumption. -/
theorem integral_gaussianPairInterpolation_stein (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (L : ℝ≥0) (hL : LipschitzWith L f) (t θ : ℝ) :
    (∫ p, fderiv ℝ f (gaussianPairRotation E θ p).1 (gaussianPairRotation E θ p).2 *
      Real.exp (t * f p.1) ∂(stdGaussian E).prod (stdGaussian E)) =
    (-t * Real.sin θ) * ∫ p,
      fderiv ℝ f p.1 (gaussianGradient f (gaussianPairRotation E θ p).1) *
        Real.exp (t * f p.1) ∂(stdGaussian E).prod (stdGaussian E) := by
  let γ := stdGaussian E
  let R := gaussianPairRotation E θ
  let Q := gaussianPairRotation E (-θ)
  let A : ℝ := |t| * (L : ℝ)
  let C : ℝ := Real.exp (|t| * ‖f 0‖)
  let H (p : E × E) := fderiv ℝ f p.1 p.2 * Real.exp (t * f (Q p).1)
  let J (p : E × E) := fderiv ℝ f (Q p).1 (gaussianGradient f p.1) * Real.exp (t * f (Q p).1)
  have hA : 0 ≤ A := by positivity
  have hC : 0 < C := Real.exp_pos _
  have hcf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hQ : Continuous Q := continuous_gaussianPairRotation (-θ)
  have hR : Continuous R := continuous_gaussianPairRotation θ
  have hweight : Continuous (fun p : E × E => Real.exp (t * f (Q p).1)) :=
    Real.continuous_exp.comp (continuous_const.mul (hf.continuous.comp hQ.fst))
  have hH : Continuous H := ((hcf.comp continuous_fst).clm_apply continuous_snd).mul hweight
  have hJ : Continuous J := ((hcf.comp hQ.fst).clm_apply
    ((continuous_gaussianGradient f hf).comp continuous_fst)).mul hweight
  have hweight_bound (p : E × E) :
      Real.exp (t * f (Q p).1) ≤ C * Real.exp (A * (‖p.1‖ + ‖p.2‖)) := by
    apply (exp_lipschitz_bound f L hL t (Q p).1).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (norm_gaussianPairRotation_fst (-θ) p) hA)) hC.le
  have hHI : Integrable H (γ.prod γ) := by
    apply integrable_gaussianPair_of_exp_bound H hH ((L : ℝ) * C) A (A + 1)
    intro p
    have hder : ‖fderiv ℝ f p.1 p.2‖ ≤ (L : ℝ) * ‖p.2‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))
    change ‖fderiv ℝ f p.1 p.2 * Real.exp (t * f (Q p).1)‖ ≤ _
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ ((L : ℝ) * ‖p.2‖) * (C * Real.exp (A * (‖p.1‖ + ‖p.2‖))) :=
        mul_le_mul hder (hweight_bound p) (Real.exp_pos _).le (by positivity)
      _ ≤ ((L : ℝ) * Real.exp ‖p.2‖) * (C * Real.exp (A * (‖p.1‖ + ‖p.2‖))) := by
        gcongr
        linarith [Real.add_one_le_exp ‖p.2‖]
      _ = _ := by
        rw [show A * ‖p.1‖ + (A + 1) * ‖p.2‖ = ‖p.2‖ + A * (‖p.1‖ + ‖p.2‖) by ring,
          Real.exp_add]
        ring
  have hJI : Integrable J (γ.prod γ) := by
    apply integrable_gaussianPair_of_exp_bound J hJ ((L : ℝ) ^ 2 * C) A A
    intro p
    have hder : ‖fderiv ℝ f (Q p).1 (gaussianGradient f p.1)‖ ≤ (L : ℝ) ^ 2 := by
      apply (ContinuousLinearMap.le_opNorm _ _).trans
      rw [norm_gaussianGradient, pow_two]
      exact mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hL)
        (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _) L.coe_nonneg
    change ‖fderiv ℝ f (Q p).1 (gaussianGradient f p.1) * Real.exp (t * f (Q p).1)‖ ≤ _
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (L : ℝ) ^ 2 * (C * Real.exp (A * (‖p.1‖ + ‖p.2‖))) :=
        mul_le_mul hder (hweight_bound p) (Real.exp_pos _).le (sq_nonneg _)
      _ = _ := by rw [mul_add]; ring
  have hslice (x : E) : (∫ y, H (x, y) ∂γ) =
      (-t * Real.sin θ) * ∫ y, J (x, y) ∂γ := by
    have h := integral_inner_exp_affine_stdGaussian f hf L hL
      (Real.cos θ • x) (gaussianGradient f x) (-Real.sin θ) t
    simpa only [H, J, Q, gaussianPairRotation, Real.cos_neg, Real.sin_neg,
      inner_gaussianGradient, mul_neg, neg_mul] using h
  have hstein : (∫ p, H p ∂γ.prod γ) = (-t * Real.sin θ) * ∫ p, J p ∂γ.prod γ := by
    rw [integral_prod _ hHI, integral_prod _ hJI]
    simp_rw [hslice]
    exact integral_const_mul _ _
  have hHrotate : (∫ p, H p ∂γ.prod γ) =
      ∫ p, fderiv ℝ f (gaussianPairRotation E θ p).1 (gaussianPairRotation E θ p).2 *
        Real.exp (t * f p.1) ∂γ.prod γ := by
    have h := integral_map (μ := γ.prod γ) hR.measurable.aemeasurable hH.aestronglyMeasurable
    rw [map_gaussianPairRotation_stdGaussian_prod E θ] at h
    simpa only [H, R, Q, gaussianPairRotation_neg_fst] using h
  have hJrotate : (∫ p, J p ∂γ.prod γ) =
      ∫ p, fderiv ℝ f p.1 (gaussianGradient f (gaussianPairRotation E θ p).1) *
        Real.exp (t * f p.1) ∂γ.prod γ := by
    have h := integral_map (μ := γ.prod γ) hR.measurable.aemeasurable hJ.aestronglyMeasurable
    rw [map_gaussianPairRotation_stdGaussian_prod E θ] at h
    simpa only [J, R, Q, gaussianPairRotation_neg_fst] using h
  exact hHrotate.symm.trans (hstein.trans (congrArg (fun z : ℝ => (-t * Real.sin θ) * z) hJrotate))

/-- Differentiated rotated Gaussian interpolation in its Stein form. -/
theorem hasDerivAt_gaussianPairInterpolation_stein (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (L : ℝ≥0) (hL : LipschitzWith L f) (t θ : ℝ) :
    HasDerivAt
      (fun a : ℝ => ∫ p, f (gaussianPairRotation E a p).1 * Real.exp (t * f p.1)
        ∂(stdGaussian E).prod (stdGaussian E))
      ((-t * Real.sin θ) * ∫ p,
        fderiv ℝ f p.1 (gaussianGradient f (gaussianPairRotation E θ p).1) *
          Real.exp (t * f p.1) ∂(stdGaussian E).prod (stdGaussian E)) θ := by
  have h := hasDerivAt_gaussianPairInterpolation_integral f hf L hL t θ
  rw [integral_gaussianPairInterpolation_stein f hf L hL t θ] at h
  exact h

/-- The gradient correlation in the rotated Stein identity is bounded by the exact Lipschitz square. -/
theorem norm_integral_gaussianPairGradient_le (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (L : ℝ≥0) (hL : LipschitzWith L f) (t θ : ℝ) :
    ‖∫ p, fderiv ℝ f p.1 (gaussianGradient f (gaussianPairRotation E θ p).1) *
      Real.exp (t * f p.1) ∂(stdGaussian E).prod (stdGaussian E)‖ ≤
      (L : ℝ) ^ 2 * ∫ x, Real.exp (t * f x) ∂stdGaussian E := by
  let γ := stdGaussian E
  let K (p : E × E) := fderiv ℝ f p.1 (gaussianGradient f (gaussianPairRotation E θ p).1) *
    Real.exp (t * f p.1)
  have hcf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hK : Continuous K := ((hcf.comp continuous_fst).clm_apply
    ((continuous_gaussianGradient f hf).comp (continuous_gaussianPairRotation θ).fst)).mul
      (Real.continuous_exp.comp (continuous_const.mul (hf.continuous.comp continuous_fst)))
  have hb (p : E × E) : ‖K p‖ ≤ (L : ℝ) ^ 2 * Real.exp (t * f p.1) := by
    change ‖fderiv ℝ f p.1 (gaussianGradient f (gaussianPairRotation E θ p).1) *
      Real.exp (t * f p.1)‖ ≤ _
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    change ‖fderiv ℝ f p.1 (gaussianGradient f (gaussianPairRotation E θ p).1)‖ ≤ _
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [norm_gaussianGradient, pow_two]
    exact mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hL)
      (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _) L.coe_nonneg
  have hweight : Integrable (fun p : E × E => Real.exp (t * f p.1)) (γ.prod γ) := by
    simpa only [mul_one] using (integrable_exp_stdGaussian_lipschitz f L hL t).mul_prod
      (integrable_const (1 : ℝ) (μ := γ))
  have hKI : Integrable K (γ.prod γ) :=
    (hweight.const_mul ((L : ℝ) ^ 2)).mono' hK.aestronglyMeasurable (Eventually.of_forall hb)
  calc
    _ ≤ ∫ p, ‖K p‖ ∂γ.prod γ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, (L : ℝ) ^ 2 * Real.exp (t * f p.1) ∂γ.prod γ :=
      integral_mono hKI.norm (hweight.const_mul _) hb
    _ = _ := by
      rw [integral_const_mul]
      have hi : (∫ p : E × E, Real.exp (t * f p.1) ∂γ.prod γ) =
          ∫ x, Real.exp (t * f x) ∂γ := by
        simpa using integral_fun_fst (μ := γ) (ν := γ) (fun x => Real.exp (t * f x))
      rw [hi]

private theorem integrableExpSet_lipschitz (f : E → ℝ) (L : ℝ≥0) (hL : LipschitzWith L f) :
    integrableExpSet f (stdGaussian E) = Set.univ := by
  ext t
  exact iff_true_intro (integrable_exp_stdGaussian_lipschitz f L hL t)

/-- Gaussian covariance bound obtained by integrating the exact rotation through a monotonicity argument. -/
theorem integral_mul_exp_sub_mean_le (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (L : ℝ≥0) (hL : LipschitzWith L f) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x, f x * Real.exp (t * f x) ∂stdGaussian E) -
      (∫ x, f x ∂stdGaussian E) * (∫ x, Real.exp (t * f x) ∂stdGaussian E) ≤
        t * (L : ℝ) ^ 2 * (∫ x, Real.exp (t * f x) ∂stdGaussian E) := by
  let γ := stdGaussian E
  let m := ∫ x, Real.exp (t * f x) ∂γ
  let A (a : ℝ) := ∫ p, f (gaussianPairRotation E a p).1 * Real.exp (t * f p.1) ∂γ.prod γ
  let K (a : ℝ) := ∫ p, fderiv ℝ f p.1 (gaussianGradient f (gaussianPairRotation E a p).1) *
    Real.exp (t * f p.1) ∂γ.prod γ
  let q := t * (L : ℝ) ^ 2 * m
  let B (a : ℝ) := A a - q * Real.cos a
  have hA (a : ℝ) : HasDerivAt A ((-t * Real.sin a) * K a) a :=
    hasDerivAt_gaussianPairInterpolation_stein f hf L hL t a
  have hB (a : ℝ) : HasDerivAt B
      (((-t * Real.sin a) * K a) - q * (-Real.sin a)) a :=
    (hA a).sub ((Real.hasDerivAt_cos a).const_mul q)
  have hmono : MonotoneOn B (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro a ha
      exact (hB a).continuousAt.continuousWithinAt
    · intro a ha
      exact (hB a).differentiableAt.differentiableWithinAt
    · intro a ha
      rw [(hB a).deriv]
      have ha' := interior_subset ha
      have hsin : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha'.1
        (by linarith [ha'.2, Real.pi_pos])
      have hK : K a ≤ (L : ℝ) ^ 2 * m :=
        (le_abs_self _).trans (norm_integral_gaussianPairGradient_le f hf L hL t a)
      have hp := mul_nonneg (mul_nonneg ht hsin) (sub_nonneg.mpr hK)
      dsimp [q]
      nlinarith
  have hzero : A 0 = ∫ x, f x * Real.exp (t * f x) ∂γ := by
    simp only [A, gaussianPairRotation, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    simpa using integral_fun_fst (μ := γ) (ν := γ) (fun x => f x * Real.exp (t * f x))
  have hlast : A (Real.pi / 2) = (∫ x, f x ∂γ) * m := by
    simp only [A, gaussianPairRotation, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_smul, one_smul, zero_add]
    have he (p : E × E) : f p.2 * Real.exp (t * f p.1) = Real.exp (t * f p.1) * f p.2 := mul_comm _ _
    simp_rw [he]
    exact (integral_prod_mul (μ := γ) (ν := γ) (fun x => Real.exp (t * f x)) f).trans (mul_comm _ _)
  have h0π : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have h := hmono ⟨le_rfl, h0π⟩ ⟨h0π, le_rfl⟩ h0π
  simp only [B, Real.cos_zero, Real.cos_pi_div_two, mul_one, mul_zero, sub_zero,
    hzero, hlast] at h
  change _ - q ≤ _ at h
  dsimp [q, m] at h
  linarith

/-- Sharp noncentered Gaussian Laplace bound for nonnegative parameters, proved by scalar Herbst monotonicity. -/
theorem integral_exp_stdGaussian_contDiff_le_of_nonneg (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (L : ℝ≥0) (hL : LipschitzWith L f) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x, Real.exp (t * f x) ∂stdGaussian E) ≤
      Real.exp (t * (∫ x, f x ∂stdGaussian E) + (L : ℝ) ^ 2 * t ^ 2 / 2) := by
  let γ := stdGaussian E
  let m := ∫ x, f x ∂γ
  let c := (L : ℝ) ^ 2
  let M (a : ℝ) := ∫ x, Real.exp (a * f x) ∂γ
  let D (a : ℝ) := ∫ x, f x * Real.exp (a * f x) ∂γ
  let G (a : ℝ) := Real.exp (-m * a - c * a ^ 2 / 2) * M a
  have hM (a : ℝ) : HasDerivAt M (D a) a := by
    have hmem : a ∈ interior (integrableExpSet f γ) := by
      rw [integrableExpSet_lipschitz f L hL, interior_univ]
      trivial
    exact hasDerivAt_mgf hmem
  have hG (a : ℝ) : HasDerivAt G
      (Real.exp (-m * a - c * a ^ 2 / 2) * (D a - (m + c * a) * M a)) a := by
    have he : HasDerivAt (fun b : ℝ => -m * b - c * b ^ 2 / 2) (-m - c * a) a := by
      convert ((hasDerivAt_id a).const_mul (-m)).sub (((hasDerivAt_id a).pow 2).const_mul (c / 2)) using 1
      · funext b
        simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
        ring
      · simp only [id_eq]
        ring
    convert he.exp.mul (hM a) using 1; ring
  have hanti : AntitoneOn G (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro a ha
      exact (hG a).continuousAt.continuousWithinAt
    · intro a ha
      exact (hG a).differentiableAt.differentiableWithinAt
    · intro a ha
      rw [(hG a).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have h := integral_mul_exp_sub_mean_le f hf L hL a (interior_subset ha)
      change D a - m * M a ≤ a * c * M a at h
      nlinarith
  have hzero : G 0 = 1 := by simp [G, M]
  have h := hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  rw [hzero] at h
  let T := m * t + c * t ^ 2 / 2
  have hfactor : G t = Real.exp (-T) * M t := by
    have he : -m * t - c * t ^ 2 / 2 = -T := by dsimp [T]; ring
    change Real.exp (-m * t - c * t ^ 2 / 2) * M t = _
    rw [he]
  rw [hfactor] at h
  change M t ≤ Real.exp (t * m + c * t ^ 2 / 2)
  calc
    M t = Real.exp T * (Real.exp (-T) * M t) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp T * 1 := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by dsimp [T]; rw [mul_one, mul_comm m t]

/-- Sharp centered Gaussian Laplace bound for nonnegative parameters. -/
theorem integral_exp_centered_stdGaussian_contDiff_le_of_nonneg (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (L : ℝ≥0) (hL : LipschitzWith L f) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x, Real.exp (t * (f x - ∫ y, f y ∂stdGaussian E)) ∂stdGaussian E) ≤
      Real.exp ((L : ℝ) ^ 2 * t ^ 2 / 2) := by
  let m := ∫ x, f x ∂stdGaussian E
  have he (x : E) : Real.exp (t * (f x - m)) = Real.exp (-t * m) * Real.exp (t * f x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change (∫ x, Real.exp (t * (f x - m)) ∂stdGaussian E) ≤ _
  simp_rw [he]
  rw [integral_const_mul]
  calc
    _ ≤ Real.exp (-t * m) * Real.exp (t * m + (L : ℝ) ^ 2 * t ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (integral_exp_stdGaussian_contDiff_le_of_nonneg f hf L hL t ht)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Sharp centered Gaussian Laplace bound for every real parameter and every C¹ globally Lipschitz observable. -/
theorem integral_exp_centered_stdGaussian_contDiff_le (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (L : ℝ≥0) (hL : LipschitzWith L f) (t : ℝ) :
    (∫ x, Real.exp (t * (f x - ∫ y, f y ∂stdGaussian E)) ∂stdGaussian E) ≤
      Real.exp ((L : ℝ) ^ 2 * t ^ 2 / 2) := by
  by_cases ht : 0 ≤ t
  · exact integral_exp_centered_stdGaussian_contDiff_le_of_nonneg f hf L hL t ht
  · have hn := integral_exp_centered_stdGaussian_contDiff_le_of_nonneg (fun x => -f x)
      hf.neg L hL.neg (-t) (by linarith)
    have he (x : E) : Real.exp ((-t) * ((-f x) - ∫ y, -f y ∂stdGaussian E)) =
        Real.exp (t * (f x - ∫ y, f y ∂stdGaussian E)) := by
      rw [integral_neg]
      congr 1
      ring
    simp_rw [he] at hn
    simpa only [neg_sq] using hn

/-- Smooth finite-dimensional Gaussian Lipschitz concentration with the exact sharp real-Hilbert variance. -/
theorem hasSubgaussianMGF_stdGaussian_of_contDiff (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (L : ℝ≥0) (hL : LipschitzWith L f) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂stdGaussian E) (L ^ 2) (stdGaussian E) where
  integrable_exp_mul t := by
    have h := (integrable_exp_stdGaussian_lipschitz f L hL t).const_mul
      (Real.exp (-t * (∫ y, f y ∂stdGaussian E)))
    apply h.congr
    apply Eventually.of_forall
    intro x
    change Real.exp (-t * (∫ y, f y ∂stdGaussian E)) * Real.exp (t * f x) =
      Real.exp (t * (f x - ∫ y, f y ∂stdGaussian E))
    rw [← Real.exp_add]
    congr 1
    ring
  mgf_le t := by
    simpa only [mgf, NNReal.coe_pow] using integral_exp_centered_stdGaussian_contDiff_le f hf L hL t

end HeatFlow
