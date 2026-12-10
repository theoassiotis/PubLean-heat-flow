module

public import HeatFlow.GaussianEllipticDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace HeatFlow

/-- The paper's shifted real elliptic quadratic form. -/
def ellipticScalarQuadratic (v : ℝ) (c a z : ℂ) : ℝ :=
  (v * ‖z - a‖ ^ 2 - (star c * (z - a) ^ 2).re) / (v ^ 2 - ‖c‖ ^ 2)

/-- The weight difference in the shifted-norm completion of squares. -/
def planarQuadraticDifference (v : ℝ) (c z : ℂ) : ℝ :=
  ellipticScalarQuadratic v c 0 z - ellipticScalarQuadratic 1 c 0 z

/-- The real-linear ellipse map at variance one. -/
def planarEllipseMap (c u : ℂ) : ℂ := u + c * star u

/-- The comparison weight has these elliptic Gaussian parameters. -/
def planarDifferenceVariance (v : ℝ) (c : ℂ) : ℝ :=
  (v + ‖c‖ ^ 2) / (1 - v)

def planarDifferencePseudocovariance (v : ℝ) (c : ℂ) : ℂ :=
  (((v + 1) / (1 - v) : ℝ) : ℂ) * c

private theorem ellipticScalarQuadratic_re_im (v : ℝ) (c a z : ℂ) :
    ellipticScalarQuadratic v c a z =
      ((v - c.re) * (z.re - a.re) ^ 2 + (v + c.re) * (z.im - a.im) ^ 2 -
        2 * c.im * (z.re - a.re) * (z.im - a.im)) / (v ^ 2 - ‖c‖ ^ 2) := by
  unfold ellipticScalarQuadratic
  rw [← Complex.normSq_eq_norm_sq (z - a)]
  congr 1
  simp only [pow_two, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem continuous_ellipticScalarQuadratic (v : ℝ) (c a : ℂ) :
    Continuous (ellipticScalarQuadratic v c a) := by
  unfold ellipticScalarQuadratic
  fun_prop

private theorem norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
/-- Exact shift and constant in Eq. (32). -/
theorem planarQuadraticCompletion (v : ℝ) (c a z : ℂ)
    (hc : ‖c‖ < v) (hv : v < 1) :
    ellipticScalarQuadratic 1 c 0 z - ellipticScalarQuadratic v c a z =
      ‖a‖ ^ 2 / (1 - v) -
        planarQuadraticDifference v c (z - planarEllipseMap c a / ((1 - v : ℝ) : ℂ)) := by
  have h1 : ‖c‖ < 1 := hc.trans hv
  have hd := ellipticScalar_discriminant_pos v c hc
  have hd1 := ellipticScalar_discriminant_pos 1 c h1
  have hv1 : 1 - v ≠ 0 := by linarith
  unfold planarQuadraticDifference planarEllipseMap
  simp only [ellipticScalarQuadratic_re_im, Complex.zero_re, Complex.zero_im, sub_zero,
    Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  simp only [norm_sq_eq_re_sq_add_im_sq] at hd hd1 ⊢
  norm_num at hd1 ⊢
  field_simp [hd.ne', hd1.ne', hv1]
  ring

theorem planarDifference_admissible (v : ℝ) (c : ℂ) (hc : ‖c‖ < v) (hv : v < 1) :
    ‖planarDifferencePseudocovariance v c‖ < planarDifferenceVariance v c := by
  have hδ : 0 < 1 - v := sub_pos.mpr hv
  have hv0 : 0 < v := (norm_nonneg c).trans_lt hc
  have hs : 0 < (v + 1) / (1 - v) := by positivity
  unfold planarDifferencePseudocovariance planarDifferenceVariance
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, div_mul_eq_mul_div]
  apply div_lt_div_of_pos_right _ hδ
  have hprod : 0 < (v - ‖c‖) * (1 - ‖c‖) :=
    mul_pos (sub_pos.mpr hc) (sub_pos.mpr (hc.trans hv))
  linarith [hprod]

theorem planarDifference_discriminant (v : ℝ) (c : ℂ) (hc : ‖c‖ < v) (hv : v < 1) :
    planarDifferenceVariance v c ^ 2 - ‖planarDifferencePseudocovariance v c‖ ^ 2 =
      (v ^ 2 - ‖c‖ ^ 2) * (1 - ‖c‖ ^ 2) / (1 - v) ^ 2 := by
  have hδ : 0 < 1 - v := sub_pos.mpr hv
  have hv0 : 0 < v := (norm_nonneg c).trans_lt hc
  have hs : 0 < (v + 1) / (1 - v) := by positivity
  unfold planarDifferencePseudocovariance planarDifferenceVariance
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, div_mul_eq_mul_div]
  rw [div_pow, div_pow, ← sub_div]
  congr 1
  ring

/-- The strictly positive comparison form is itself an elliptic Gaussian quadratic form. -/
theorem planarQuadraticDifference_eq (v : ℝ) (c z : ℂ) (hc : ‖c‖ < v) (hv : v < 1) :
    planarQuadraticDifference v c z =
      ellipticScalarQuadratic (planarDifferenceVariance v c)
        (planarDifferencePseudocovariance v c) 0 z := by
  have hδ : 0 < 1 - v := sub_pos.mpr hv
  have hd := ellipticScalar_discriminant_pos v c hc
  have hd1 : 0 < 1 - ‖c‖ ^ 2 := by
    simpa using ellipticScalar_discriminant_pos 1 c (hc.trans hv)
  have hre : (star (planarDifferencePseudocovariance v c) * z ^ 2).re =
      ((v + 1) / (1 - v)) * (star c * z ^ 2).re := by
    let t : ℝ := (v + 1) / (1 - v)
    change (star ((t : ℂ) * c) * z ^ 2).re = t * (star c * z ^ 2).re
    have ht : star (t : ℂ) = (t : ℂ) := by simp
    rw [star_mul, ht]
    rw [show star c * (t : ℂ) * z ^ 2 = (t : ℂ) * (star c * z ^ 2) from by ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold planarQuadraticDifference ellipticScalarQuadratic
  simp only [sub_zero, one_pow, one_mul, hre]
  rw [planarDifference_discriminant v c hc hv]
  unfold planarDifferenceVariance
  field_simp [hδ.ne', hd.ne', hd1.ne']
  ring

theorem planarQuadraticDifference_pos (v : ℝ) (c z : ℂ) (hc : ‖c‖ < v) (hv : v < 1)
    (hz : z ≠ 0) : 0 < planarQuadraticDifference v c z := by
  let e := ellipticScalarCLE (planarDifferenceVariance v c) (planarDifferencePseudocovariance v c)
    (planarDifference_admissible v c hc hv)
  rw [planarQuadraticDifference_eq v c z hc hv]
  simp only [ellipticScalarQuadratic, sub_zero]
  rw [← ellipticScalarCLE_symm_norm_sq _ _ (planarDifference_admissible v c hc hv)]
  apply sq_pos_of_pos (norm_pos_iff.mpr ?_)
  intro h
  exact hz (e.symm.injective (by simpa using h))

/-- The source quadratic majorant in Eq. (28), defined on the whole plane. -/
def planarEllipseQuadraticPotential (c z : ℂ) : ℝ :=
  ellipticScalarQuadratic 1 c 0 z / 2 - 1 / 2

/-- At the paper's parametrized shift the completion is exactly Eq. (34). -/
theorem planarEllipseQuadraticPotential_sub_shifted (v : ℝ) (c u z : ℂ)
    (hc : ‖c‖ < v) (hv : v < 1) :
    2 * planarEllipseQuadraticPotential c z -
        ellipticScalarQuadratic v c (((1 - v : ℝ) : ℂ) * u) z =
      -1 + (1 - v) * ‖u‖ ^ 2 - planarQuadraticDifference v c (z - planarEllipseMap c u) := by
  let δ : ℝ := 1 - v
  have hδ : 0 < δ := sub_pos.mpr hv
  have hn : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hs : planarEllipseMap c ((δ : ℂ) * u) / (δ : ℂ) = planarEllipseMap c u := by
    have hstar : star (δ : ℂ) = (δ : ℂ) := by simp
    simp only [planarEllipseMap, star_mul, hstar]
    field_simp
  have hr : ‖(δ : ℂ) * u‖ ^ 2 / δ = δ * ‖u‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    field_simp
  have h := planarQuadraticCompletion v c ((δ : ℂ) * u) z hc hv
  change ellipticScalarQuadratic 1 c 0 z - ellipticScalarQuadratic v c ((δ : ℂ) * u) z =
    ‖(δ : ℂ) * u‖ ^ 2 / δ - planarQuadraticDifference v c
      (z - planarEllipseMap c ((δ : ℂ) * u) / (δ : ℂ)) at h
  rw [hs, hr] at h
  unfold planarEllipseQuadraticPotential
  change _ = -1 + δ * ‖u‖ ^ 2 - _
  linarith

end HeatFlow
