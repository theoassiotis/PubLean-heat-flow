module

public import HeatFlow.EllipticMeanDensityBounds
public import HeatFlow.EllipticMeasure
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exterior localization of the tilted mean density and a Gaussian spatial tail. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace HeatFlow

/-- The explicit real-linear inverse of the source's variance-one ellipse map. -/
def unitEllipseInverse (c z : ℂ) : ℂ :=
  (z-c*star z) / (((1-‖c‖^2 : ℝ)) : ℂ)

theorem ellipseCLM_unitEllipseInverse (c z : ℂ) (hc : ‖c‖ < 1) :
    ellipseCLM 1 c (unitEllipseInverse c z) = z := by
  have hd : 0 < 1-‖c‖^2 := by nlinarith [norm_nonneg c]
  have hdC : (((1-‖c‖^2 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hstar : star (((1-‖c‖^2 : ℝ)) : ℂ) = (((1-‖c‖^2 : ℝ)) : ℂ) := by simp
  have hcc : c*star c = ((‖c‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [ellipseCLM_apply, Real.sqrt_one, Complex.ofReal_one, one_mul, div_one,
    unitEllipseInverse, star_div₀, hstar, star_sub, star_mul, star_star]
  rw [← mul_div_assoc, ← add_div]
  apply (div_eq_iff hdC).mpr
  calc
    _ = z - (c*star c)*z := by ring
    _ = _ := by rw [hcc]; push_cast; ring

theorem one_lt_norm_unitEllipseInverse_of_not_mem (c z : ℂ) (hc : ‖c‖ < 1)
    (hz : z ∉ ellipse 1 c) : 1 < ‖unitEllipseInverse c z‖ := by
  by_contra h
  apply hz
  refine ⟨unitEllipseInverse c z, le_of_not_gt h, ?_⟩
  exact (ellipseCLM_unitEllipseInverse c z hc).symm

private theorem norm_sq_sub_elliptic (c z : ℂ) :
    ‖z-c*star z‖^2 = (1+‖c‖^2)*‖z‖^2 - 2*(star c*z^2).re := by
  rw [← Complex.normSq_eq_norm_sq (z-c*star z), ← Complex.normSq_eq_norm_sq c, ← Complex.normSq_eq_norm_sq z]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    pow_two]
  ring

/-- The exact derivative at the untitled endpoint is the squared inverse-ellipse
radius minus one, making exterior localization explicit. -/
theorem hasDerivAt_ellipticMehlerRate_one (c z : ℂ) (hc : ‖c‖ < 1) :
    HasDerivAt (fun t : ℝ => ellipticMehlerExponent c z t -
      ellipticScalarQuadratic 1 c 0 z - Real.log t)
      (‖unitEllipseInverse c z‖^2-1) 1 := by
  let a := ‖c‖^2
  let b := ‖z‖^2
  let d := (star c*z^2).re
  have hd : 0 < 1-a := by dsimp [a]; nlinarith [norm_nonneg c]
  have hnum : HasDerivAt (fun t : ℝ => t*(b-t*d)) (b-2*d) 1 := by
    convert (hasDerivAt_id (1 : ℝ)).mul ((hasDerivAt_const (1 : ℝ) b).sub
      ((hasDerivAt_id (1 : ℝ)).mul_const d)) using 1
    · funext t
      simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    · simp only [Pi.sub_apply, id_eq]
      ring
  have hden : HasDerivAt (fun t : ℝ => 1-a*t^2) (-2*a) 1 := by
    convert ((hasDerivAt_id (1 : ℝ)).pow 2).const_mul a |>.const_sub 1 using 1
    · funext t
      simp only [Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring
  have hq := hnum.div hden (by simpa only [one_pow, mul_one] using hd.ne')
  have hf := (hq.sub_const (ellipticScalarQuadratic 1 c 0 z)).sub (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0))
  have hinv : ‖unitEllipseInverse c z‖^2 = ((1+a)*b-2*d)/(1-a)^2 := by
    rw [unitEllipseInverse, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd, div_pow, norm_sq_sub_elliptic]
  convert hf using 1
  · rfl
  · simp only [one_pow, mul_one, one_mul, inv_one]
    rw [hinv]
    field_simp
    ring

/-- Every exterior point admits a strictly decaying fractional Mehler exponent. -/
theorem exists_ellipticMehlerExponent_lt_outside (c z : ℂ) (hc : ‖c‖ < 1)
    (hz : z ∉ ellipse 1 c) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ellipticMehlerExponent c z t - ellipticScalarQuadratic 1 c 0 z - Real.log t < 0 := by
  let f : ℝ → ℝ := fun t => ellipticMehlerExponent c z t - ellipticScalarQuadratic 1 c 0 z - Real.log t
  have hd : 0 < ‖unitEllipseInverse c z‖^2-1 := by
    have h := one_lt_norm_unitEllipseInverse_of_not_mem c z hc hz
    nlinarith [norm_nonneg (unitEllipseInverse c z)]
  have hf : HasDerivAt f (‖unitEllipseInverse c z‖^2-1) 1 := hasDerivAt_ellipticMehlerRate_one c z hc
  have hs : Tendsto (slope f 1) (𝓝[<] (1 : ℝ)) (𝓝 (‖unitEllipseInverse c z‖^2-1)) :=
    hf.tendsto_slope.mono_left (nhdsWithin_mono _ (fun t ht => ne_of_lt ht))
  have hp : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
    (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  obtain ⟨t, ht, ht1, ht0⟩ := ((hs.eventually (lt_mem_nhds hd)).and (hlt.and hp)).exists
  refine ⟨t, ht0, ht1, ?_⟩
  rw [slope_def_field] at ht
  have hneg : f t - f 1 < 0 := by
    rcases div_pos_iff.mp ht with h | h
    · exact (not_lt_of_ge (sub_nonpos.mpr ht1.le) h.2).elim
    · exact h.1
  have hf1 : f 1 = 0 := by simp [f, ellipticMehlerExponent_one]
  simpa only [hf1, sub_zero] using hneg

private theorem elliptic_cross_abs_le (c z : ℂ) :
    |(star c*z^2).re| ≤ ‖c‖*‖z‖^2 := by
  calc
    _ ≤ ‖star c*z^2‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [norm_mul, norm_star, norm_pow]

/-- Uniform quadratic coercivity on every strict variance-one ellipse parameter. -/
theorem norm_sq_div_two_le_ellipticScalarQuadratic_one (c z : ℂ) (hc : ‖c‖ < 1) :
    ‖z‖^2/2 ≤ ellipticScalarQuadratic 1 c 0 z := by
  have hD : 0 < 1-‖c‖^2 := by nlinarith [norm_nonneg c]
  have hcross := (le_abs_self ((star c*z^2).re)).trans (elliptic_cross_abs_le c z)
  simp only [ellipticScalarQuadratic, sub_zero, one_mul, one_pow]
  apply (le_div_iff₀ hD).mpr
  have hp := mul_nonneg (sq_nonneg (1-‖c‖)) (sq_nonneg ‖z‖)
  nlinarith

/-- A fixed fractional Mehler exponent has a uniform Gaussian upper rate. -/
theorem ellipticMehlerExponent_one_eighth_le (c z : ℂ) (hc : ‖c‖ < 1) :
    ellipticMehlerExponent c z (1/8) ≤ ‖z‖^2/7 := by
  have hD : 0 < 1-‖c‖^2*(1/8 : ℝ)^2 := by nlinarith [norm_nonneg c]
  have hcross := (neg_le_abs ((star c*z^2).re)).trans (elliptic_cross_abs_le c z)
  unfold ellipticMehlerExponent
  apply (div_le_iff₀ hD).mpr
  have hp : 0 ≤ (1-‖c‖)*(8+‖c‖)*‖z‖^2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hc.le) (by positivity)) (sq_nonneg _)
  nlinarith

/-- The complete fixed-tilt rate is dominated by an integrable Gaussian spatial tail. -/
theorem ellipticMehlerRate_one_eighth_le (c z : ℂ) (hc : ‖c‖ < 1) :
    ellipticMehlerExponent c z (1/8) - ellipticScalarQuadratic 1 c 0 z - Real.log (1/8) ≤
      Real.log 8 - ‖z‖^2/4 := by
  have hq := ellipticMehlerExponent_one_eighth_le c z hc
  have hQ := norm_sq_div_two_le_ellipticScalarQuadratic_one c z hc
  have hlog : Real.log (1/8 : ℝ) = -Real.log 8 := by
    rw [show (1/8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hlog]
  nlinarith [sq_nonneg ‖z‖]

end HeatFlow
