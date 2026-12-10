module

public import HeatFlow.FiniteGaussianDirectionalStein
public import HeatFlow.GaussianLipschitzConcentration
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace HeatFlow

/-- Differentiation of the actual rotated Gaussian interpolation for a smooth
Lipschitz observable. Domination is independent of the rotation angle. -/
theorem hasDerivAt_gaussianPairInterpolation_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (L : ℝ≥0) (hL : LipschitzWith L f)
    (t θ : ℝ) :
    HasDerivAt
      (fun a : ℝ => ∫ p, f (gaussianPairRotation E a p).1 * Real.exp (t * f p.1)
        ∂(stdGaussian E).prod (stdGaussian E))
      (∫ p, fderiv ℝ f (gaussianPairRotation E θ p).1 (gaussianPairRotation E θ p).2 *
        Real.exp (t * f p.1) ∂(stdGaussian E).prod (stdGaussian E)) θ := by
  let γ := stdGaussian E
  let F (a : ℝ) (p : E × E) := f (gaussianPairRotation E a p).1 * Real.exp (t * f p.1)
  let D (a : ℝ) (p : E × E) :=
    fderiv ℝ f (gaussianPairRotation E a p).1 (gaussianPairRotation E a p).2 *
      Real.exp (t * f p.1)
  let g (x : E) := Real.exp (t * f x)
  let A := |t| * (L : ℝ)
  let C := Real.exp (|t| * ‖f 0‖)
  have hg (x : E) : g x ≤ C * Real.exp (A * ‖x‖) := by
    have h := hL.dist_le_mul x 0
    simp only [dist_eq_norm, sub_zero] at h
    have hfpos : |f x| ≤ (L : ℝ) * ‖x‖ + ‖f 0‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_norm_sub_add (f x) (f 0)).trans (add_le_add h le_rfl)
    dsimp [g, C, A]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |t * f x| := le_abs_self _
      _ ≤ |t| * ((L : ℝ) * ‖x‖ + ‖f 0‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hfpos (abs_nonneg _)
      _ = _ := by rw [Real.norm_eq_abs]; ring
  have hcg : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul hf.continuous)
  have hgI : Integrable g γ := by
    apply ((integrable_exp_mul_norm_stdGaussian A (E := E)).const_mul C).mono'
      hcg.aestronglyMeasurable
    filter_upwards with x
    change ‖g x‖ ≤ C * Real.exp (A * ‖x‖)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hg x
  have hngI : Integrable (fun x : E => ‖x‖ * g x) γ := by
    apply ((integrable_exp_mul_norm_stdGaussian (A + 1) (E := E)).const_mul C).mono'
      (continuous_norm.mul hcg).aestronglyMeasurable
    filter_upwards with x
    change ‖‖x‖ * g x‖ ≤ C * Real.exp ((A + 1) * ‖x‖)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    calc
      _ ≤ Real.exp ‖x‖ * (C * Real.exp (A * ‖x‖)) :=
        mul_le_mul (by linarith [Real.add_one_le_exp ‖x‖]) (hg x)
          (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring
  let B (p : E × E) := (L : ℝ) * (‖p.1‖ + ‖p.2‖) * g p.1
  have hB : Integrable B (γ.prod γ) := by
    have h₁ : Integrable (fun p : E × E => (‖p.1‖ * g p.1) * (1 : ℝ)) (γ.prod γ) :=
      hngI.mul_prod (integrable_const _)
    have h₂ : Integrable (fun p : E × E => g p.1 * ‖p.2‖) (γ.prod γ) :=
      hgI.mul_prod (IsGaussian.integrable_id (μ := γ)).norm
    convert (h₁.add h₂).const_mul (L : ℝ) using 1
    funext p
    change _ = (L : ℝ) * ((‖p.1‖ * g p.1) * 1 + g p.1 * ‖p.2‖)
    unfold B
    ring
  have hmag (a : ℝ) (p : E × E) : ‖(gaussianPairRotation E a p).2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
    unfold gaussianPairRotation
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))
      (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
  have hD (a : ℝ) (p : E × E) : ‖D a p‖ ≤ B p := by
    change ‖fderiv ℝ f (gaussianPairRotation E a p).1 (gaussianPairRotation E a p).2 *
      g p.1‖ ≤ _
    rw [norm_mul, show ‖g p.1‖ = g p.1 from abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (norm_fderiv_le_of_lipschitz ℝ hL) (hmag a p) (norm_nonneg _) L.coe_nonneg)
  have hrot (a : ℝ) : Continuous (gaussianPairRotation E a) := by
    rw [gaussianPairRotation_eq_clm]
    exact (ContinuousLinearMap.rotation a).continuous
  have hFm (a : ℝ) : Continuous (F a) :=
    (hf.continuous.comp (hrot a).fst).mul (hcg.comp continuous_fst)
  have hFint : Integrable (F θ) (γ.prod γ) := by
    have hnorm (x : E) : ‖f x‖ ≤ (L : ℝ) * ‖x‖ + ‖f 0‖ := by
      have h := hL.dist_le_mul x 0
      simp only [dist_eq_norm, sub_zero] at h
      exact (norm_le_norm_sub_add (f x) (f 0)).trans (add_le_add h le_rfl)
    apply (hB.add ((hgI.mul_prod (integrable_const (1 : ℝ) (μ := γ))).const_mul ‖f 0‖)).mono'
      (hFm θ).aestronglyMeasurable
    filter_upwards with p
    have h₁ : ‖(gaussianPairRotation E θ p).1‖ ≤ ‖p.1‖ + ‖p.2‖ := by
      unfold gaussianPairRotation
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))
    change ‖f (gaussianPairRotation E θ p).1 * g p.1‖ ≤ B p + ‖f 0‖ * (g p.1 * 1)
    rw [norm_mul, show ‖g p.1‖ = g p.1 from abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ ((L : ℝ) * (‖p.1‖ + ‖p.2‖) + ‖f 0‖) * g p.1 :=
        mul_le_mul_of_nonneg_right ((hnorm _).trans
          (add_le_add (mul_le_mul_of_nonneg_left h₁ L.coe_nonneg) le_rfl))
          (Real.exp_pos _).le
      _ = _ := by unfold B; ring
  have hDf : ∀ a p, HasDerivAt (F · p) (D a p) a := by
    intro a p
    have h := ((Real.hasDerivAt_cos a).smul_const p.1).add ((Real.hasDerivAt_sin a).smul_const p.2)
    have hrot : HasDerivAt (fun q => (gaussianPairRotation E q p).1) (gaussianPairRotation E a p).2 a := h
    have hchain := (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt a hrot
    exact hchain.mul_const _
  have hDm : AEStronglyMeasurable (D θ) (γ.prod γ) := by
    have hContD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
    have hh := (hContD.comp (hrot θ).fst).clm_apply (hrot θ).snd
    exact (hh.mul (hcg.comp continuous_fst)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (s := Set.univ) (bound := B) Filter.univ_mem
    (Eventually.of_forall fun a => (hFm a).aestronglyMeasurable) hFint hDm
    (Eventually.of_forall fun p a _ => hD a p) hB
    (Eventually.of_forall fun p a _ => hDf a p)).2

end HeatFlow
