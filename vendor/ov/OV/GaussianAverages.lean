module

public import OV.GaussianMatrixConjugation
public import Mathlib.Probability.Independence.CharacteristicFunction

/-! # Scalar Gaussian identities for the GUE coordinate convention -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

theorem stdGaussian_complex_star : (stdGaussian ℂ).map (star : ℂ → ℂ) = stdGaussian ℂ :=
  stdGaussian_map Complex.conjLIE

theorem stdGaussian_complex_re : (stdGaussian ℂ).map Complex.re = gaussianReal 0 1 := by
  rw [stdGaussian_complex_eq_prod, Measure.map_map (by fun_prop)
    Complex.measurableEquivRealProd.symm.measurable]
  have he : Complex.re ∘ Complex.measurableEquivRealProd.symm = Prod.fst := by
    funext p
    rfl
  rw [he]
  simp

theorem stdGaussian_complex_average :
    ((stdGaussian ℂ).prod (stdGaussian ℂ)).map
      (fun p : ℂ × ℂ => (2 : ℝ)⁻¹ • (p.1 + star p.2)) = standardComplexGaussian := by
  have hsecond : ((stdGaussian ℂ).prod (stdGaussian ℂ)).map
      (fun p : ℂ × ℂ => star p.2) = stdGaussian ℂ := by
    change Measure.map ((star : ℂ → ℂ) ∘ Prod.snd) _ = _
    rw [← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod]
    simp only [measure_univ, one_smul]
    exact stdGaussian_complex_star
  have hind : IndepFun (Prod.fst : ℂ × ℂ → ℂ) (fun p => star p.2)
      ((stdGaussian ℂ).prod (stdGaussian ℂ)) :=
    indepFun_prod measurable_id (by fun_prop)
  have hsum := hind.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop)
  have hfirst : ((stdGaussian ℂ).prod (stdGaussian ℂ)).map (Prod.fst : ℂ × ℂ → ℂ) =
      stdGaussian ℂ := by simp
  rw [hfirst, hsecond] at hsum
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_smul_comp (by fun_prop), hsum, Pi.mul_apply,
    standardComplexGaussian, charFun_map_smul]
  simp only [charFun_stdGaussian]
  rw [← Complex.exp_add]
  have hs : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  have hsc : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    have hh := congrArg Complex.ofReal hs
    push_cast at hh
    norm_num at hh
    simpa only [inv_pow, one_div] using hh
  simp only [mul_pow, hsc]
  ring

end OV.MatrixModel
