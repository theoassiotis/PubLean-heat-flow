module

public import HeatFlow.WeightedIntervalOutlierControl
public import HeatFlow.WeakConvergence
import HeatFlow.DiskPotentialPortmanteau
import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Topology

namespace HeatFlow

/-- The real coordinate of the orthogonal projection onto the closed interval. -/
def intervalRootProjection (R : ℝ) (z : ℂ) : ℝ := min R (max (-R) z.re)

theorem continuous_intervalRootProjection (R : ℝ) : Continuous (intervalRootProjection R) :=
  continuous_const.min (continuous_const.max Complex.continuous_re)

theorem intervalRootProjection_mem (R : ℝ) (hR : 0 < R) (z : ℂ) :
    intervalRootProjection R z ∈ Icc (-R) R :=
  ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

private theorem abs_sub_intervalRootProjection_le (R : ℝ) (hR : 0 < R) {x : ℝ}
    (hx : x ∈ Icc (-R) R) (z : ℂ) : |x - intervalRootProjection R z| ≤ |x - z.re| := by
  by_cases hlo : z.re ≤ -R
  · rw [intervalRootProjection, max_eq_left hlo, min_eq_right (by linarith : -R ≤ R),
      abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr (hlo.trans hx.1))]
    linarith
  · have hlow : -R ≤ z.re := (lt_of_not_ge hlo).le
    by_cases hhi : R ≤ z.re
    · rw [intervalRootProjection, max_eq_right hlow, min_eq_left hhi,
        abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hhi))]
      linarith
    · rw [intervalRootProjection, max_eq_right hlow, min_eq_right (lt_of_not_ge hhi).le]

theorem norm_sub_intervalRootProjection_le (R : ℝ) (hR : 0 < R) {x : ℝ}
    (hx : x ∈ Icc (-R) R) (z : ℂ) : ‖(x : ℂ) - (intervalRootProjection R z : ℂ)‖ ≤ ‖(x : ℂ) - z‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_sub_intervalRootProjection_le R hR hx z).trans
    (by simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((x : ℂ) - z))

private theorem norm_complex_sub_real_sq (z : ℂ) (x : ℝ) :
    ‖z - (x : ℂ)‖ ^ 2 = (z.re - x) ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

theorem dist_intervalRootProjection_eq_infDist (R : ℝ) (hR : 0 < R) (z : ℂ) :
    dist z (intervalRootProjection R z : ℂ) = Metric.infDist z (arcsineInterval R) := by
  have hm : (intervalRootProjection R z : ℂ) ∈ arcsineInterval R :=
    ⟨intervalRootProjection R z, intervalRootProjection_mem R hR z, rfl⟩
  apply le_antisymm _ (Metric.infDist_le_dist_of_mem hm)
  apply (Metric.le_infDist ⟨_, hm⟩).mpr
  rintro _ ⟨x, hx, rfl⟩
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_complex_sub_real_sq, norm_complex_sub_real_sq]
  apply add_le_add_left
  have ha : |z.re - intervalRootProjection R z| ≤ |z.re - x| := by
    by_cases hlo : z.re ≤ -R
    · rw [intervalRootProjection, max_eq_left hlo, min_eq_right (by linarith : -R ≤ R),
        abs_of_nonpos (sub_nonpos.mpr hlo), abs_of_nonpos (sub_nonpos.mpr (hlo.trans hx.1))]
      linarith [hx.1]
    · have hlow : -R ≤ z.re := (lt_of_not_ge hlo).le
      by_cases hhi : R ≤ z.re
      · rw [intervalRootProjection, max_eq_right hlow, min_eq_left hhi,
          abs_of_nonneg (sub_nonneg.mpr hhi), abs_of_nonneg (sub_nonneg.mpr (hx.2.trans hhi))]
        linarith [hx.2]
      · simp only [intervalRootProjection, max_eq_right hlow, min_eq_right (lt_of_not_ge hhi).le,
          sub_self, abs_zero, abs_nonneg]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2

/-- The empirical zero law pushed onto the interval, retaining all multiplicities. -/
def intervalProjectedZeroMeasure (R : ℝ) (N : Size) (p : Polynomial ℂ) : Measure ℝ :=
  (zeroMeasure N p).map (intervalRootProjection R)

theorem isProbabilityMeasure_intervalProjectedZeroMeasure (R : ℝ) (N : Size) (p : Polynomial ℂ)
    (hdegree : p.natDegree = (N : ℕ)) : IsProbabilityMeasure (intervalProjectedZeroMeasure R N p) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_intervalRootProjection R).measurable.aemeasurable).mpr
    (isProbabilityMeasure_zeroMeasure N p hdegree)

theorem intervalProjectedZeroMeasure_ae_mem (R : ℝ) (hR : 0 < R) (N : Size) (p : Polynomial ℂ) :
    ∀ᵐ y ∂intervalProjectedZeroMeasure R N p, y ∈ Icc (-R) R := by
  rw [intervalProjectedZeroMeasure,
    ae_map_iff (p := fun y => y ∈ Icc (-R) R)
      (continuous_intervalRootProjection R).measurable.aemeasurable measurableSet_Icc]
  exact ae_of_all _ (intervalRootProjection_mem R hR)

private theorem ae_mem_roots_zeroMeasure (N : Size) (p : Polynomial ℂ) :
    ∀ᵐ z ∂zeroMeasure N p, z ∈ (↑p.roots.toFinset : Set ℂ) := by
  classical
  apply mem_ae_iff.mpr
  rw [zeroMeasure, smul_apply, smul_eq_mul]
  have hsum (s : Set ℂ) (hs : MeasurableSet s) (l : Multiset ℂ) (hl : ∀ z ∈ l, z ∉ s) :
      (l.map (fun z => Measure.dirac z)).sum s = 0 := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons z l ih =>
      have hz := hl z (Multiset.mem_cons_self z l)
      have hh := ih (by intro w hw; exact hl w (Multiset.mem_cons_of_mem hw))
      simp only [Multiset.map_cons, Multiset.sum_cons, add_apply, hh, add_zero]
      rw [Measure.dirac_apply' _ hs, indicator_of_notMem hz]
  have hh := hsum (↑p.roots.toFinset : Set ℂ)ᶜ p.roots.toFinset.finite_toSet.measurableSet.compl
    p.roots (by intro z hz; simp [hz])
  change _ * (p.roots.map (fun z => Measure.dirac z)).sum (↑p.roots.toFinset : Set ℂ)ᶜ = 0
  rw [hh, mul_zero]


private theorem arcsine_nullSingleton (R : ℝ) : NullSingletonClass (complexArcsineMeasure R) := by
  constructor
  intro z
  rw [complexArcsineMeasure, Measure.map_apply Complex.measurable_ofReal (measurableSet_singleton z)]
  apply measure_mono_null (t := ({z.re} : Set ℝ))
  · intro x hx
    change (x : ℂ) = z at hx
    simpa only [Set.mem_singleton_iff, Complex.ofReal_re] using congrArg Complex.re hx
  · exact (withDensity_absolutelyContinuous _ _) (measure_singleton z.re)

private theorem logPotential_projected_eq_integral (R : ℝ) (N : Size) (p : Polynomial ℂ) (x : ℂ) :
    logPotential (intervalProjectedZeroMeasure R N p) x =
      ∫ z, Real.log ‖x - (intervalRootProjection R z : ℂ)‖ ∂zeroMeasure N p := by
  have hm : Measurable (realLogKernel x) := realLogKernel_measurable x
  rw [logPotential, intervalProjectedZeroMeasure, integral_map
    (continuous_intervalRootProjection R).measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

private theorem integrable_logPotential_projected (R : ℝ) (hR : 0 < R) (N : Size)
    (p : Polynomial ℂ) (hdegree : p.natDegree = (N : ℕ)) :
    Integrable (logPotential (intervalProjectedZeroMeasure R N p)) (complexArcsineMeasure R) := by
  let _ := complexArcsineMeasure_probability R hR
  let _ := isProbabilityMeasure_zeroMeasure N p hdegree
  let k : ℂ × ℂ → ℝ := fun q => Real.log ‖q.2 - (intervalRootProjection R q.1 : ℂ)‖
  have hc := continuous_intervalRootProjection R
  have hm : Measurable k := by
    dsimp only [k]
    exact Real.measurable_log.comp (measurable_snd.sub
      (Complex.measurable_ofReal.comp (hc.measurable.comp measurable_fst))).norm
  have hi : Integrable k ((zeroMeasure N p).prod (complexArcsineMeasure R)) :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨
      ae_of_all _ (fun z => by
        change Integrable (fun x : ℂ => Real.log ‖x - (intervalRootProjection R z : ℂ)‖)
          (complexArcsineMeasure R)
        exact integrable_log_norm_sub_complexArcsine R hR _),
      integrable_real_zeroMeasure N p _⟩
  rw [show logPotential (intervalProjectedZeroMeasure R N p) =
      (fun x => ∫ z, Real.log ‖x - (intervalRootProjection R z : ℂ)‖ ∂zeroMeasure N p)
    from funext (logPotential_projected_eq_integral R N p)]
  exact hi.integral_prod_right

private theorem polynomialLogPotential_sub_le_of_weightedSup (R : ℝ)
    (U : ℂ → ℝ) (hU : Continuous U) (N : Size) (p : Polynomial ℂ) (η : ℝ)
    (hs : weightedArcsinePolynomialSup R U (N : ℕ) p ≤ Real.exp (η * (N : ℝ)))
    {x : ℂ} (hx : x ∈ arcsineInterval R) (hp : p.eval x ≠ 0) :
    polynomialLogPotential N p x - U x ≤ η := by
  have hcont : Continuous (fun z => ‖p.eval z‖ * Real.exp (-(N : ℝ) * U z)) :=
    p.continuous.norm.mul (Real.continuous_exp.comp (hU.const_mul _))
  have hbdd := ((isCompact_arcsineInterval R).image hcont).bddAbove
  have hle := (le_csSup hbdd (mem_image_of_mem
    (fun z => ‖p.eval z‖ * Real.exp (-(N : ℝ) * U z)) hx)).trans hs
  have hl := Real.log_le_log (mul_pos (norm_pos_iff.mpr hp) (Real.exp_pos _)) hle
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hl
  unfold polynomialLogPotential
  change (N : ℝ)⁻¹ * Real.log ‖p.eval x‖ - U x ≤ η
  rw [← div_eq_inv_mul, sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast N.pos : 0 < (N : ℝ))]
  linarith

private theorem ae_projected_potential_sub_le_of_weightedSup (R : ℝ) (hR : 0 < R)
    (U : ℂ → ℝ) (hU : Continuous U) (N : Size) (p : Polynomial ℂ) (hp : p.Monic) (η : ℝ)
    (hs : weightedArcsinePolynomialSup R U (N : ℕ) p ≤ Real.exp (η * (N : ℝ))) :
    ∀ᵐ x ∂complexArcsineMeasure R,
      logPotential (intervalProjectedZeroMeasure R N p) x - U x ≤ η := by
  classical
  let _ := arcsine_nullSingleton R
  let S := p.roots.toFinset ∪ p.roots.toFinset.image (fun z => (intervalRootProjection R z : ℂ))
  have hS : ∀ᵐ x ∂complexArcsineMeasure R, x ∉ S :=
    measure_eq_zero_iff_ae_notMem.mp (S.finite_toSet.measure_zero _)
  have hK : ∀ᵐ x ∂complexArcsineMeasure R, x ∈ arcsineInterval R :=
    mem_ae_iff.mpr (complexArcsineMeasure_compl_interval R)
  filter_upwards [hK, hS] with x hx hs'
  obtain ⟨a, ha, rfl⟩ := hx
  have heval : p.eval (a : ℂ) ≠ 0 := by
    intro he
    exact hs' (Finset.mem_union.mpr (Or.inl (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hp.ne_zero).mpr he))))
  have hj : ∀ᵐ z ∂zeroMeasure N p,
      Real.log ‖(a : ℂ) - (intervalRootProjection R z : ℂ)‖ ≤ Real.log ‖(a : ℂ) - z‖ := by
    filter_upwards [ae_mem_roots_zeroMeasure N p] with z hz
    have hne : (a : ℂ) - (intervalRootProjection R z : ℂ) ≠ 0 := by
      intro he
      exact hs' (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨z, hz, (sub_eq_zero.mp he).symm⟩)))
    exact Real.log_le_log (norm_pos_iff.mpr hne) (norm_sub_intervalRootProjection_le R hR ha z)
  have hi := integral_mono_ae (integrable_real_zeroMeasure N p _) (integrable_real_zeroMeasure N p _) hj
  rw [← logPotential_projected_eq_integral, integral_log_norm_zeroMeasure,
    ← log_norm_eval_eq_rootLogSum hp heval] at hi
  exact (sub_le_sub_right hi _).trans
    (polynomialLogPotential_sub_le_of_weightedSup R U hU N p η hs ⟨a, ha, rfl⟩ heval)

/-- Eq. (50) gives convergence in arcsine (L^1) of the projected empirical logarithmic potentials. -/
theorem tendsto_integral_abs_projectedPotential_sub_of_weightedNormSq (R : ℝ) (hR : 0 < R)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (-R) R)
    (hU : Continuous (logPotential μ)) (p : ℕ → Polynomial ℂ)
    (hmonic : ∀ n, (p n).Monic) (hdegree : ∀ n, (p n).natDegree = n + 1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      weightedPolynomialNormSq (complexArcsineMeasure R) (logPotential μ) (n + 1) (p n) ≤
        Real.exp (ε * (n : ℝ))) :
    Tendsto (fun n : ℕ => ∫ x, |logPotential (intervalProjectedZeroMeasure R
      ⟨n + 1, Nat.succ_pos n⟩ (p n)) x - logPotential μ x| ∂complexArcsineMeasure R) atTop (𝓝 0) := by
  let _ := complexArcsineMeasure_probability R hR
  have hK : ∀ᵐ x ∂complexArcsineMeasure R, x ∈ arcsineInterval R :=
    mem_ae_iff.mpr (complexArcsineMeasure_compl_interval R)
  have hiU : Integrable (logPotential μ) (complexArcsineMeasure R) := by
    have h := hU.continuousOn.integrableOn_compact (μ := complexArcsineMeasure R)
      (isCompact_arcsineInterval R)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hK] at h
  apply tendsto_order.mpr
  constructor
  · exact fun a ha => Eventually.of_forall fun _ => ha.trans_le (integral_nonneg fun _ => abs_nonneg _)
  · intro a ha
    let η := a / 3
    have hη : 0 < η := by dsimp only [η]; positivity
    filter_upwards [eventually_weightedArcsinePolynomialSup_le_exp_of_normSq R hR _ hU p
      (fun n => (hdegree n).le) hbound η hη] with n hn
    let N : Size := ⟨n + 1, Nat.succ_pos n⟩
    let ν := intervalProjectedZeroMeasure R N (p n)
    let _ := isProbabilityMeasure_intervalProjectedZeroMeasure R N (p n) (hdegree n)
    have hm : (∫ x, logPotential ν x ∂complexArcsineMeasure R) = Real.log (R / 2) :=
      integral_logPotential_complexArcsine R hR ν (intervalProjectedZeroMeasure_ae_mem R hR N (p n))
    have hi := integrable_logPotential_projected R hR N (p n) (hdegree n)
    have hd : Integrable (fun x => logPotential ν x - logPotential μ x) (complexArcsineMeasure R) :=
      hi.sub hiU
    have hs : Real.exp (η * (n : ℝ)) ≤ Real.exp (η * (N : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) hη.le
    have hv := ae_projected_potential_sub_le_of_weightedSup R hR _ hU N (p n) (hmonic n) η (hn.trans hs)
    have he : (∫ x, |logPotential ν x - logPotential μ x| ∂complexArcsineMeasure R) ≤ 2 * η := by
      calc
        _ ≤ ∫ x, 2 * η - (logPotential ν x - logPotential μ x) ∂complexArcsineMeasure R := by
          apply integral_mono_ae hd.abs ((integrable_const _).sub hd)
          filter_upwards [hv] with x hx
          change |logPotential ν x - logPotential μ x| ≤ 2 * η - (logPotential ν x - logPotential μ x)
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        _ = _ := by
          rw [integral_sub (integrable_const _) hd, integral_sub hi hiU, hm,
            integral_logPotential_complexArcsine R hR μ hμ, sub_self, sub_zero]
          simp
    exact he.trans_lt (by dsimp only [η]; linarith)

end HeatFlow
