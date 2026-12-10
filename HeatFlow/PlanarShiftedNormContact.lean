module

public import HeatFlow.PlanarShiftedNormLowerBound
public import HeatFlow.PolynomialLogPotential
public import HeatFlow.PlanarStirlingTails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Deterministic localization of near-contact points from shifted Gaussian norm rates. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter Set Metric
open scoped Topology ENNReal
namespace HeatFlow

/-- Every admissible elliptic quadratic has an explicit Euclidean coercivity constant. -/
theorem norm_sq_div_add_norm_le_ellipticScalarQuadratic (v : ℝ) (c a z : ℂ)
    (hc : ‖c‖ < v) :
    ‖z-a‖^2 / (v+‖c‖) ≤ ellipticScalarQuadratic v c a z := by
  have hD : 0 < v^2-‖c‖^2 := ellipticScalar_discriminant_pos v c hc
  have hv : 0 < v := (norm_nonneg c).trans_lt hc
  have hnum : (v-‖c‖)*‖z-a‖^2 ≤ v*‖z-a‖^2 - (star c*(z-a)^2).re := by
    have hb : (star c*(z-a)^2).re ≤ ‖c‖*‖z-a‖^2 := by
      calc
        _ ≤ ‖star c*(z-a)^2‖ := Complex.re_le_norm _
        _ = _ := by rw [norm_mul, norm_star, norm_pow]
    nlinarith
  have hm := div_le_div_of_nonneg_right hnum hD.le
  have he : ((v-‖c‖)*‖z-a‖^2)/(v^2-‖c‖^2) = ‖z-a‖^2/(v+‖c‖) := by
    have hp : v+‖c‖ ≠ 0 := (add_pos_of_pos_of_nonneg hv (norm_nonneg c)).ne'
    field_simp [hD.ne', hp]
    ring
  exact he ▸ hm

def planarDifferenceCoercivity (v : ℝ) (c : ℂ) : ℝ :=
  (planarDifferenceVariance v c + ‖planarDifferencePseudocovariance v c‖)⁻¹

theorem planarDifferenceCoercivity_pos (v : ℝ) (c : ℂ) (hc : ‖c‖ < v) (hv : v < 1) :
    0 < planarDifferenceCoercivity v c := by
  apply inv_pos.mpr
  have h := planarDifference_admissible v c hc hv
  linarith [norm_nonneg (planarDifferencePseudocovariance v c)]

theorem planarQuadraticDifference_ge_norm_sq (v : ℝ) (c w : ℂ) (hc : ‖c‖ < v) (hv : v < 1) :
    planarDifferenceCoercivity v c * ‖w‖^2 ≤ planarQuadraticDifference v c w := by
  rw [planarQuadraticDifference_eq v c w hc hv]
  simpa only [sub_zero, div_eq_mul_inv, mul_comm, planarDifferenceCoercivity] using
    norm_sq_div_add_norm_le_ellipticScalarQuadratic (planarDifferenceVariance v c)
      (planarDifferencePseudocovariance v c) 0 w (planarDifference_admissible v c hc hv)

theorem planarQuadraticDifference_ge_outside_ball (v : ℝ) (c z₀ z : ℂ)
    (hc : ‖c‖ < v) (hv : v < 1) (r : ℝ) (hr : 0 ≤ r) (hz : z ∉ ball z₀ r) :
    planarDifferenceCoercivity v c * r^2 ≤ planarQuadraticDifference v c (z-z₀) := by
  have hnorm : r ≤ ‖z-z₀‖ := by simpa only [mem_ball, dist_eq_norm, not_lt] using hz
  exact (mul_le_mul_of_nonneg_left (sq_le_sq₀ hr (norm_nonneg _)|>.mpr hnorm)
    (planarDifferenceCoercivity_pos v c hc hv).le).trans
      (planarQuadraticDifference_ge_norm_sq v c _ hc hv)

private theorem ellipticScalarQuadratic_double (v : ℝ) (c a z : ℂ) :
    ellipticScalarQuadratic (2*v) ((2 : ℂ)*c) a z = ellipticScalarQuadratic v c a z / 2 := by
  have hre : (star ((2 : ℂ)*c)*(z-a)^2).re = 2*(star c*(z-a)^2).re := by
    simp only [star_mul, star_ofNat]
    rw [show star c * (2 : ℂ) * (z-a)^2 = (2 : ℂ)*(star c*(z-a)^2) by ring]
    simp
  unfold ellipticScalarQuadratic
  rw [hre, norm_mul]
  norm_num
  rw [show (2*v)^2-(2*‖c‖)^2 = 4*(v^2-‖c‖^2) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  norm_num
  ring

/-- Doubling both covariance parameters divides the normalized quadratic by two
and the planar density prefactor by two. -/
theorem planarShiftedGaussianDensity_double_identity (N : Size) (v : ℝ) (c a z : ℂ)
    (hc : ‖c‖ < v) :
    planarShiftedGaussianDensity N v c a z =
      2 * Real.exp (-(N : ℝ) * ellipticScalarQuadratic v c a z / 2) *
        planarShiftedGaussianDensity N (2*v) ((2 : ℂ)*c) a z := by
  have hD : 0 < v^2-‖c‖^2 := ellipticScalar_discriminant_pos v c hc
  have hs : Real.sqrt ((2*v)^2-‖(2 : ℂ)*c‖^2) = 2*Real.sqrt (v^2-‖c‖^2) := by
    rw [norm_mul]
    norm_num
    rw [show (2*v)^2-(2*‖c‖)^2 = 4*(v^2-‖c‖^2) by ring, Real.sqrt_mul (by norm_num)]
    norm_num
  unfold planarShiftedGaussianDensity
  rw [ellipticScalarQuadratic_double, hs]
  have he : Real.exp (-(N : ℝ)*ellipticScalarQuadratic v c a z/2) *
      Real.exp (-(N : ℝ)*(ellipticScalarQuadratic v c a z/2)) =
      Real.exp (-(N : ℝ)*ellipticScalarQuadratic v c a z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpref : 2*((N : ℝ)/(Real.pi*(2*Real.sqrt (v^2-‖c‖^2)))) =
      (N : ℝ)/(Real.pi*Real.sqrt (v^2-‖c‖^2)) := by field_simp
  calc
    _ = (2*((N : ℝ)/(Real.pi*(2*Real.sqrt (v^2-‖c‖^2))))) *
      (Real.exp (-(N : ℝ)*ellipticScalarQuadratic v c a z/2) *
        Real.exp (-(N : ℝ)*(ellipticScalarQuadratic v c a z/2))) := by rw [he, hpref]
    _ = _ := by ring

/-- An exact Gaussian spatial tail comparison, with no probabilistic concentration input. -/
theorem planarShiftedGaussianDensity_le_double_of_quadratic_le
    (N : Size) (v : ℝ) (c a z : ℂ) (hc : ‖c‖ < v) (b : ℝ)
    (hb : b ≤ ellipticScalarQuadratic v c a z) :
    planarShiftedGaussianDensity N v c a z ≤
      2 * Real.exp (-(N : ℝ)*b/2) * planarShiftedGaussianDensity N (2*v) ((2 : ℂ)*c) a z := by
  rw [planarShiftedGaussianDensity_double_identity N v c a z hc]
  apply mul_le_mul_of_nonneg_right _ (planarShiftedGaussianDensity_nonneg _ _ _ _ _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hn : 0 ≤ (N : ℝ) := by positivity
  nlinarith

/-- The fixed comparison Gaussian used to integrate the common spatial envelope. -/
def planarContactReferenceDensity (v : ℝ) (c u z : ℂ) : ℝ :=
  planarShiftedGaussianDensity 1 (2*planarDifferenceVariance v c)
    ((2 : ℂ)*planarDifferencePseudocovariance v c) (planarEllipseMap c u) z

def planarContactComparisonConstant (v : ℝ) (c : ℂ) : ℝ :=
  Real.sqrt ((2*planarDifferenceVariance v c)^2-‖(2 : ℂ)*planarDifferencePseudocovariance v c‖^2) /
    Real.sqrt (v^2-‖c‖^2)

private theorem planarContact_double_admissible (v : ℝ) (c : ℂ) (hc : ‖c‖ < v) (hv : v < 1) :
    ‖(2 : ℂ)*planarDifferencePseudocovariance v c‖ < 2*planarDifferenceVariance v c := by
  rw [norm_mul]
  norm_num
  nlinarith [planarDifference_admissible v c hc hv]

theorem planarContactComparisonConstant_pos (v : ℝ) (c : ℂ) (hc : ‖c‖ < v) (hv : v < 1) :
    0 < planarContactComparisonConstant v c :=
  div_pos (Real.sqrt_pos.mpr (ellipticScalar_discriminant_pos _ _ (planarContact_double_admissible v c hc hv)))
    (Real.sqrt_pos.mpr (ellipticScalar_discriminant_pos v c hc))

private theorem planarContact_reference_quadratic (v : ℝ) (c u z : ℂ) (hc : ‖c‖ < v) (hv : v < 1) :
    ellipticScalarQuadratic (2*planarDifferenceVariance v c)
      ((2 : ℂ)*planarDifferencePseudocovariance v c) (planarEllipseMap c u) z =
    planarQuadraticDifference v c (z-planarEllipseMap c u)/2 := by
  rw [ellipticScalarQuadratic_double, planarQuadraticDifference_eq v c _ hc hv]
  simp only [ellipticScalarQuadratic, sub_zero]

private theorem polynomial_norm_sq_exp_log (N : Size) (p : Polynomial ℂ) (z : ℂ) (hz : p.eval z ≠ 0) :
    ‖p.eval z‖^2 = Real.exp (2*(N : ℝ)*polynomialLogPotential N p z) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  have he : 2*(N : ℝ)*polynomialLogPotential N p z = Real.log (‖p.eval z‖^2) := by
    rw [polynomialLogPotential, Real.log_pow]
    field_simp
    norm_num
    ring
  rw [he, Real.exp_log (sq_pos_of_pos (norm_pos_iff.mpr hz))]

private theorem shifted_norm_density_representation
    (N : Size) (v : ℝ) (c a : ℂ) (hc : ‖c‖ < v) (p : Polynomial ℂ) :
    Integrable (fun z => planarShiftedGaussianDensity N v c a z * ‖p.eval z‖^2) volume ∧
    planarShiftedPolynomialNormSq N v c a p =
      ∫ z, planarShiftedGaussianDensity N v c a z * ‖p.eval z‖^2 := by
  have hm : Measurable (fun z => ENNReal.ofReal (planarShiftedGaussianDensity N v c a z)) :=
    (continuous_planarShiftedGaussianDensity N v c a).measurable.ennreal_ofReal
  have hfin : ∀ᵐ z : ℂ ∂volume, ENNReal.ofReal (planarShiftedGaussianDensity N v c a z) < ∞ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have he : (fun z => (ENNReal.ofReal (planarShiftedGaussianDensity N v c a z)).toReal • ‖p.eval z‖^2) =
      (fun z => planarShiftedGaussianDensity N v c a z * ‖p.eval z‖^2) := by
    funext z
    rw [ENNReal.toReal_ofReal (planarShiftedGaussianDensity_nonneg _ _ _ _ _), smul_eq_mul]
  constructor
  · have hi := integrable_planarShiftedGaussian_polynomial_norm_sq N v c a p
    rw [planarShiftedGaussianLaw_eq_withDensity N v c a hc,
      integrable_withDensity_iff_integrable_smul' hm hfin, he] at hi
    exact hi
  · rw [planarShiftedPolynomialNormSq, planarShiftedGaussianLaw_eq_withDensity N v c a hc,
      integral_withDensity_eq_integral_toReal_smul hm hfin, he]

/-- A local fixed deficit plus a sufficiently small global error forces a strict
exponential loss in the literal shifted polynomial norm. -/
theorem planarShiftedPolynomialNormSq_le_of_local_gap
    (N : Size) (v : ℝ) (c u : ℂ) (hc : ‖c‖ < v) (hv : v < 1)
    (p : Polynomial ℂ) (r η : ℝ) (hr : 0 < r) (hη : 0 < η)
    (hglobal : ∀ z, p.eval z ≠ 0 → polynomialLogPotential N p z ≤
      planarEllipseQuadraticPotential c z + planarDifferenceCoercivity v c*r^2/8)
    (hgap : ∀ z ∈ ball (planarEllipseMap c u) r, p.eval z ≠ 0 →
      polynomialLogPotential N p z ≤ planarEllipseQuadraticPotential c z - η) :
    planarShiftedPolynomialNormSq N v c (((1-v : ℝ) : ℂ)*u) p ≤
      (planarContactComparisonConstant v c * (N : ℝ)) *
        Real.exp ((N : ℝ)*(-1+(1-v)*‖u‖^2-min η (planarDifferenceCoercivity v c*r^2/4))) := by
  let z₀ := planarEllipseMap c u
  let a : ℂ := (((1-v : ℝ) : ℂ)*u)
  let S : ℝ := -1+(1-v)*‖u‖^2
  let b : ℝ := planarDifferenceCoercivity v c*r^2
  let δ : ℝ := min η (b/4)
  let K := planarContactComparisonConstant v c
  have hK := planarContactComparisonConstant_pos v c hc hv
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show (1 : ℕ) ≤ (N : ℕ) from N.pos)
  have hb : 0 < b := mul_pos (planarDifferenceCoercivity_pos v c hc hv) (sq_pos_of_pos hr)
  have hδ1 : δ ≤ η := min_le_left _ _
  have hδ2 : δ ≤ b/4 := min_le_right _ _
  have hpoint (z : ℂ) : planarShiftedGaussianDensity N v c a z * ‖p.eval z‖^2 ≤
      (K*(N : ℝ)*Real.exp ((N : ℝ)*(S-δ))) * planarContactReferenceDensity v c u z := by
    by_cases hz : p.eval z = 0
    · rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      exact mul_nonneg (by positivity) (planarShiftedGaussianDensity_nonneg _ _ _ _ _)
    have hB : 0 ≤ planarQuadraticDifference v c (z-z₀) :=
      (mul_nonneg (planarDifferenceCoercivity_pos v c hc hv).le (sq_nonneg _)).trans
        (planarQuadraticDifference_ge_norm_sq v c _ hc hv)
    have he : (N : ℝ)*(2*polynomialLogPotential N p z-ellipticScalarQuadratic v c a z) ≤
        (N : ℝ)*(S-δ)-planarQuadraticDifference v c (z-z₀)/2 := by
      have hcomp := planarEllipseQuadraticPotential_sub_shifted v c u z hc hv
      change 2*planarEllipseQuadraticPotential c z-ellipticScalarQuadratic v c a z =
        S-planarQuadraticDifference v c (z-z₀) at hcomp
      by_cases hin : z ∈ ball z₀ r
      · have hg := hgap z hin hz
        have hp1 := mul_nonneg (show 0 ≤ (N : ℝ)-1/2 by linarith) hB
        have hp2 := mul_nonneg (show 0 ≤ (N : ℝ) by linarith) (sub_nonneg.mpr hδ1)
        have hp3 := mul_nonneg (show 0 ≤ (N : ℝ) by linarith) (show 0 ≤ η by linarith)
        nlinarith
      · have hg := hglobal z hz
        have hBout : b ≤ planarQuadraticDifference v c (z-z₀) :=
          planarQuadraticDifference_ge_outside_ball v c z₀ z hc hv r hr.le hin
        have hp1 := mul_nonneg (show 0 ≤ (N : ℝ)-1 by linarith) hB
        have hp2 := mul_nonneg (show 0 ≤ (N : ℝ) by linarith) (sub_nonneg.mpr hδ2)
        have hp3 := mul_nonneg (show 0 ≤ (N : ℝ) by linarith) (sub_nonneg.mpr hBout)
        nlinarith
    rw [polynomial_norm_sq_exp_log N p z hz]
    unfold planarShiftedGaussianDensity
    rw [mul_assoc, ← Real.exp_add]
    have hcoef : 0 ≤ (N : ℝ)/(Real.pi*Real.sqrt (v^2-‖c‖^2)) := by positivity
    calc
      _ ≤ ((N : ℝ)/(Real.pi*Real.sqrt (v^2-‖c‖^2))) *
          Real.exp ((N : ℝ)*(S-δ)-planarQuadraticDifference v c (z-z₀)/2) := by
        apply mul_le_mul_of_nonneg_left _ hcoef
        apply Real.exp_le_exp.mpr
        nlinarith
      _ = _ := by
        change _ = (K*(N : ℝ)*Real.exp ((N : ℝ)*(S-δ))) * planarShiftedGaussianDensity 1
          (2*planarDifferenceVariance v c) ((2 : ℂ)*planarDifferencePseudocovariance v c) z₀ z
        rw [planarShiftedGaussianDensity, planarContact_reference_quadratic v c u z hc hv]
        simp only [PNat.val_ofNat, Nat.cast_one]
        have hs : Real.sqrt ((2*planarDifferenceVariance v c)^2-‖(2 : ℂ)*planarDifferencePseudocovariance v c‖^2) ≠ 0 :=
          (Real.sqrt_pos.mpr (ellipticScalar_discriminant_pos _ _ (planarContact_double_admissible v c hc hv))).ne'
        have hcoefeq : (N : ℝ)/(Real.pi*Real.sqrt (v^2-‖c‖^2)) =
            (K*(N : ℝ)) * (1/(Real.pi*Real.sqrt ((2*planarDifferenceVariance v c)^2-‖(2 : ℂ)*planarDifferencePseudocovariance v c‖^2))) := by
          let R := Real.sqrt ((2*planarDifferenceVariance v c)^2-‖(2 : ℂ)*planarDifferencePseudocovariance v c‖^2)
          let D := Real.sqrt (v^2-‖c‖^2)
          change (N : ℝ)/(Real.pi*D) = (R/D*(N : ℝ))*(1/(Real.pi*R))
          have hcan : R*R⁻¹ = 1 := mul_inv_cancel₀ hs
          simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
          calc
            _ = ((N : ℝ)*Real.pi⁻¹*D⁻¹)*(R*R⁻¹)  := by rw [hcan, mul_one]; ring
            _ = _ := by ring
        have hexp : Real.exp ((N : ℝ)*(S-δ)-planarQuadraticDifference v c (z-z₀)/2) =
            Real.exp ((N : ℝ)*(S-δ)) * Real.exp (-(planarQuadraticDifference v c (z-z₀)/2)) := by
          rw [← Real.exp_add, sub_eq_add_neg]
        rw [hcoefeq, hexp]
        dsimp [z₀]
        simp only [neg_one_mul]
        ac_rfl
  obtain ⟨hi, hnorm⟩ := shifted_norm_density_representation N v c a hc p
  have href := integrable_planarShiftedGaussianDensity (1 : Size) _ _ z₀ (planarContact_double_admissible v c hc hv)
  rw [hnorm]
  have hh := integral_mono hi (href.const_mul (K*(N : ℝ)*Real.exp ((N : ℝ)*(S-δ)))) hpoint
  rw [integral_const_mul, integral_planarShiftedGaussianDensity (1 : Size) _ _ z₀
    (planarContact_double_admissible v c hc hv), mul_one] at hh
  exact hh

/-- Deterministic contact consequence of the exact shifted-norm rate and a global
vanishing upper error, corresponding to the localization argument in §4.3.
All polynomial inequalities are asserted only away from roots. -/
theorem eventually_near_contact_of_shifted_norm_rate
    (v : ℝ) (c u : ℂ) (hc : ‖c‖ < v) (hv : v < 1)
    (q : Size → Polynomial ℂ) (hq : ∀ N, (q N).Monic)
    (hrate : Tendsto (fun N : Size =>
      Real.log (planarShiftedPolynomialNormSq N v c (((1-v : ℝ) : ℂ)*u) (q N)) / (N : ℝ))
      atTop (𝓝 (-1+(1-v)*‖u‖^2)))
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : Size in atTop, ∀ z : ℂ, (q N).eval z ≠ 0 →
      polynomialLogPotential N (q N) z ≤ planarEllipseQuadraticPotential c z + ε)
    (r η : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ N : Size in atTop, ∃ z ∈ ball (planarEllipseMap c u) r, (q N).eval z ≠ 0 ∧
      planarEllipseQuadraticPotential c z - η < polynomialLogPotential N (q N) z := by
  let S : ℝ := -1+(1-v)*‖u‖^2
  let b : ℝ := planarDifferenceCoercivity v c*r^2
  let δ : ℝ := min η (b/4)
  let K : ℝ := planarContactComparisonConstant v c
  let J : Size → ℝ := fun N => planarShiftedPolynomialNormSq N v c (((1-v : ℝ) : ℂ)*u) (q N)
  have hb : 0 < b := mul_pos (planarDifferenceCoercivity_pos v c hc hv) (sq_pos_of_pos hr)
  have hδ : 0 < δ := lt_min hη (by positivity)
  have hK : 0 < K := planarContactComparisonConstant_pos v c hc hv
  have hpref : Tendsto (fun N : Size => Real.log (K*(N : ℝ))/(N : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : Size => (N : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_real_size_atTop
    have h := (hinv.const_mul (Real.log K)).add tendsto_log_div_size
    convert h using 1
    · funext N
      have hn : (N : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
      rw [Real.log_mul hK.ne' hn, add_div]
      ring
    · simp
  have hlow : ∀ᶠ N : Size in atTop, S-δ/4 < Real.log (J N)/(N : ℝ) :=
    hrate.eventually (lt_mem_nhds (by dsimp [S]; linarith))
  have hpref' : ∀ᶠ N : Size in atTop, Real.log (K*(N : ℝ))/(N : ℝ) < δ/4 :=
    hpref.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hupper (b/8) (by positivity), hlow, hpref'] with N hglobal hlower hpre
  by_contra hcontact
  have hgap : ∀ z ∈ ball (planarEllipseMap c u) r, (q N).eval z ≠ 0 →
      polynomialLogPotential N (q N) z ≤ planarEllipseQuadraticPotential c z - η := by
    intro z hz hne
    exact le_of_not_gt (fun h => hcontact ⟨z, hz, hne, h⟩)
  have hfinite : J N ≤ (K*(N : ℝ))*Real.exp ((N : ℝ)*(S-δ)) :=
    planarShiftedPolynomialNormSq_le_of_local_gap N v c u hc hv (q N) r η hr hη hglobal hgap
  have hJ : 0 < J N := planarShiftedPolynomialNormSq_pos N v c _ hc (hq N)
  have hn : 0 < (N : ℝ) := by exact_mod_cast N.pos
  have hlog := Real.log_le_log hJ hfinite
  rw [Real.log_mul (mul_pos hK hn).ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hn.le
  have hbound : Real.log (J N)/(N : ℝ) ≤ Real.log (K*(N : ℝ))/(N : ℝ) + (S-δ) := by
    convert hdiv using 1
    field_simp
  linarith

end HeatFlow
