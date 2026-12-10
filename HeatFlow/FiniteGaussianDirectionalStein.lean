module

public import HeatFlow.GaussianPairRotation
public import HeatFlow.GaussianRealFiniteCoordinateStein
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace BigOperators

namespace HeatFlow

/-- Directional Gaussian integration by parts on an actual finite-dimensional
inner-product space. The smooth observable and its derivative have
exponential growth bounds, and directional integrability is explicit. -/
theorem integral_fderiv_apply_stdGaussian_eq_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (hf : Differentiable ℝ f) (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hb : ∀ x, |f x| ≤ C * Real.exp (a * ‖x‖))
    (hD : ∀ x, ‖fderiv ℝ f x‖ ≤ C * Real.exp (a * ‖x‖))
    (hi₁ : ∀ v, Integrable (fun x => fderiv ℝ f x v) (stdGaussian E))
    (hi₂ : ∀ v, Integrable (fun x => ⟪v, x⟫_ℝ * f x) (stdGaussian E))
    (v : E) :
    (∫ x, fderiv ℝ f x v ∂stdGaussian E) = ∫ x, ⟪v, x⟫_ℝ * f x ∂stdGaussian E := by
  let I := Fin (Module.finrank ℝ E)
  let b : OrthonormalBasis I ℝ E := stdOrthonormalBasis ℝ E
  let S (x : I → ℝ) : E := ∑ i, x i • b i
  let γ : Measure (I → ℝ) := Measure.pi (fun _ : I => gaussianReal 0 1)
  have hS : Continuous S := by
    unfold S
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hmap : γ.map S = stdGaussian E :=
    (stdGaussian_eq_map_pi_orthonormalBasis b).symm
  have hMP : MeasurePreserving S γ (stdGaussian E) := ⟨hS.measurable, hmap⟩
  have hupdate (i : I) (y : I → ℝ) (t : ℝ) :
      S (Function.update y i t) = S (Function.update y i 0) + t • b i := by
    have h : (∑ j, Function.update y i t j • b j) -
        (∑ j, Function.update y i 0 j • b j) = t • b i := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Function.update_of_ne hj]
      · simp
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hcoord (x : I → ℝ) (i : I) : ⟪b i, S x⟫_ℝ = x i := by
    simp [S, inner_sum, real_inner_smul_right, b.inner_eq_ite]
  have hdir (i : I) :
      (∫ x, fderiv ℝ f x (b i) ∂stdGaussian E) =
        ∫ x, ⟪b i, x⟫_ℝ * f x ∂stdGaussian E := by
    let g (x : I → ℝ) := f (S x)
    let dg (x : I → ℝ) := fderiv ℝ f (S x) (b i)
    have hd (y : I → ℝ) (x : ℝ) :
        HasDerivAt (fun t => g (Function.update y i t)) (dg (Function.update y i x)) x := by
      have hu : HasDerivAt (fun t => S (Function.update y i t)) (b i) x := by
        rw [show (fun t => S (Function.update y i t)) =
          (fun t => S (Function.update y i 0) + t • b i) from funext (hupdate i y)]
        simpa only [one_smul] using
          (((hasDerivAt_id' x).smul_const (b i)).const_add (S (Function.update y i 0)))
      exact (hf (S (Function.update y i x))).hasFDerivAt.comp_hasDerivAt x hu
    have hdm : Measurable dg :=
      ((ContinuousLinearMap.measurable_apply (b i)).comp (measurable_fderiv ℝ f)).comp hS.measurable
    have he (y : I → ℝ) (t : ℝ) :
        Real.exp (a * ‖S (Function.update y i t)‖) ≤
          Real.exp (a * ‖S (Function.update y i 0)‖) * Real.exp (a * |t|) := by
      rw [hupdate, ← Real.exp_add, ← mul_add]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ ha
      exact (norm_add_le _ _).trans (by simp [norm_smul, b.norm_eq_one])
    have hB (y : I → ℝ) : ∃ (D a : ℝ), 0 ≤ D ∧
        (∀ t : ℝ, |g (Function.update y i t)| ≤ D * Real.exp (a * |t|)) ∧
        (∀ t : ℝ, |dg (Function.update y i t)| ≤ D * Real.exp (a * |t|)) := by
      refine ⟨C * Real.exp (a * ‖S (Function.update y i 0)‖), a, by positivity, ?_, ?_⟩
      · intro t
        exact (hb _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (he y t) hC)
      · intro t
        have hh : |dg (Function.update y i t)| ≤ ‖fderiv ℝ f (S (Function.update y i t))‖ := by
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [b.norm_eq_one, mul_one])
        exact hh.trans ((hD _).trans
          (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (he y t) hC))
    have hIg : Integrable dg γ := hMP.integrable_comp_of_integrable (hi₁ (b i))
    have hIx : Integrable (fun x : I → ℝ => x i * g x) γ := by
      have hi := hMP.integrable_comp_of_integrable (hi₂ (b i))
      simpa only [Function.comp_def, hcoord, g] using hi
    have h := integral_gaussianReal_pi_coordinate_smooth_stein i g dg hd hdm hB hIg hIx
    have hm₁ : (∫ x, fderiv ℝ f x (b i) ∂stdGaussian E) = ∫ x, dg x ∂γ := by
      rw [← hmap] at *
      exact integral_map hS.measurable.aemeasurable (hi₁ (b i)).aestronglyMeasurable
    have hm₂ : (∫ x, ⟪b i, x⟫_ℝ * f x ∂stdGaussian E) =
        ∫ x, ⟪b i, S x⟫_ℝ * g x ∂γ := by
      rw [← hmap] at *
      exact integral_map hS.measurable.aemeasurable (hi₂ (b i)).aestronglyMeasurable
    simp_rw [hcoord] at hm₂
    exact hm₁.trans (h.trans hm₂.symm)
  have hdf (x : E) : fderiv ℝ f x v =
      ∑ i : I, b.repr v i * fderiv ℝ f x (b i) := by
    conv_lhs => rw [← b.sum_repr v]
    simp [map_sum]
  have hxf (x : E) : ⟪v, x⟫_ℝ * f x =
      ∑ i : I, b.repr v i * (⟪b i, x⟫_ℝ * f x) := by
    conv_lhs => rw [← b.sum_repr v]
    simp [sum_inner, real_inner_smul_left, Finset.sum_mul, mul_assoc]
  simp_rw [hdf, hxf]
  rw [integral_finsetSum, integral_finsetSum]
  · simp_rw [integral_const_mul, hdir]
  · intro i _
    exact (hi₂ (b i)).const_mul _
  · intro i _
    exact (hi₁ (b i)).const_mul _

/-- Standard real Gaussian measures integrate every exponential of the norm. -/
theorem integrable_exp_mul_norm_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a : ℝ) :
    Integrable (fun x : E => Real.exp (a * ‖x‖)) (stdGaussian E) := by
  obtain ⟨δ, hδ, hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  apply (hi.const_mul (Real.exp (a ^ 2 / (4 * δ)))).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : a * ‖x‖ - δ * ‖x‖ ^ 2 ≤ a ^ 2 / (4 * δ) :=
    (le_div_iff₀ (by positivity : 0 < 4 * δ)).mpr (by
      nlinarith [sq_nonneg (2 * δ * ‖x‖ - a)])
  linarith

/-- The directional Gaussian integration by parts identity under exponential
growth bounds, with the required Gaussian integrability discharged. -/
theorem integral_fderiv_apply_stdGaussian_of_exponential_growth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (hf : Differentiable ℝ f) (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hb : ∀ x, |f x| ≤ C * Real.exp (a * ‖x‖))
    (hD : ∀ x, ‖fderiv ℝ f x‖ ≤ C * Real.exp (a * ‖x‖))
    (v : E) :
    (∫ x, fderiv ℝ f x v ∂stdGaussian E) = ∫ x, ⟪v, x⟫_ℝ * f x ∂stdGaussian E := by
  apply integral_fderiv_apply_stdGaussian_eq_inner f hf C a hC ha hb hD _ _ v
  · intro w
    apply ((integrable_exp_mul_norm_stdGaussian a (E := E)).const_mul (C * ‖w‖)).mono'
      (((ContinuousLinearMap.measurable_apply w).comp (measurable_fderiv ℝ f)).aestronglyMeasurable)
    filter_upwards with x
    calc
      _ ≤ ‖fderiv ℝ f x‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * Real.exp (a * ‖x‖)) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _)
      _ = _ := by ring
  · intro w
    apply ((integrable_exp_mul_norm_stdGaussian (a + 1) (E := E)).const_mul (C * ‖w‖)).mono'
      (((continuous_const.inner continuous_id).mul hf.continuous).aestronglyMeasurable)
    filter_upwards with x
    change ‖⟪w, x⟫_ℝ * f x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    have hn : ‖x‖ ≤ Real.exp ‖x‖ := by linarith [Real.add_one_le_exp ‖x‖]
    calc
      _ ≤ (‖w‖ * ‖x‖) * (C * Real.exp (a * ‖x‖)) :=
        mul_le_mul (abs_real_inner_le_norm _ _) (hb x) (abs_nonneg _) (by positivity)
      _ ≤ (‖w‖ * Real.exp ‖x‖) * (C * Real.exp (a * ‖x‖)) := by gcongr
      _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring

end HeatFlow
