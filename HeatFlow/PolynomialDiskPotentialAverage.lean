module

public import HeatFlow.DiskPotentialPortmanteau
public import HeatFlow.PlanarShiftedNormLowerBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual disk-averaged logarithmic polynomial potentials as continuous tests of empirical zeros. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Real Set Metric Filter
open scoped Topology ENNReal

namespace HeatFlow

/-- Translation of the exact single-root disk potential to an arbitrary spatial disk. -/
theorem integral_ball_log_norm_sub_eq_diskLogPotential (w b : ℂ) (R : ℝ) (hR : 0 < R) :
    (∫ z in ball b R, Real.log ‖z - w‖) = Real.pi * R ^ 2 * diskLogPotential R (w - b) := by
  have hpre : (fun z : ℂ => z + b) ⁻¹' ball b R = ball 0 R := by
    ext z
    simp [mem_ball, dist_eq_norm]
  have hh := (measurePreserving_add_right (volume : Measure ℂ) b).setIntegral_preimage_emb
    (Homeomorph.addRight b).measurableEmbedding (fun z : ℂ => Real.log ‖z - w‖) (ball b R)
  rw [hpre] at hh
  have he : (∫ z in ball b R, Real.log ‖z - w‖) = ∫ z in ball (0 : ℂ) R, Real.log ‖z - (w - b)‖ := by
    rw [← hh]
    apply setIntegral_congr_fun measurableSet_ball
    intro z _
    change Real.log ‖z + b - w‖ = Real.log ‖z - (w - b)‖
    rw [show z + b - w = z - (w - b) by ring]
  rw [he, diskLogPotential, ← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne')), one_mul]

private theorem integral_rootLogSum_ball (p : Polynomial ℂ) (b : ℂ) (R : ℝ) :
    (∫ z in ball b R, rootLogSum p z) =
      (p.roots.map (fun w => ∫ z in ball b R, Real.log ‖z - w‖)).sum := by
  have hs (s : Multiset ℂ) :
      IntegrableOn (fun z : ℂ => (s.map (fun w => Real.log ‖z - w‖)).sum) (ball b R) volume ∧
      (∫ z in ball b R, (s.map (fun w => Real.log ‖z - w‖)).sum) =
        (s.map (fun w => ∫ z in ball b R, Real.log ‖z - w‖)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      have hw : IntegrableOn (fun z : ℂ => Real.log ‖z - w‖) (ball b R) volume :=
        ((locallyIntegrable_log_norm_sub_complex w).integrableOn_isCompact (isCompact_closedBall b R)).mono_set
          ball_subset_closedBall
      simp only [Multiset.map_cons, Multiset.sum_cons]
      refine ⟨hw.add ih.1, ?_⟩
      rw [integral_add hw ih.1, ih.2]
  exact (hs p.roots).2

private theorem integral_multiset_dirac_real (s : Multiset ℂ) (f : ℂ → ℝ) :
    Integrable f (s.map (fun w => Measure.dirac w)).sum ∧
      (∫ w, f w ∂(s.map (fun w => Measure.dirac w)).sum) = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨integrable_add_measure.mpr ⟨integrable_dirac (by simp), ih.1⟩, ?_⟩
    rw [integral_add_measure (integrable_dirac (by simp)) ih.1, integral_dirac, ih.2]

/-- Actual real integrals against the finite zero measure. -/
theorem integral_real_zeroMeasure (N : Size) (p : Polynomial ℂ) (f : ℂ → ℝ) :
    (∫ w, f w ∂zeroMeasure N p) = ((N : ℝ)⁻¹) * (p.roots.map f).sum := by
  rw [zeroMeasure, integral_smul_measure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [(integral_multiset_dirac_real p.roots f).2]

/-- The actual normalized disk average is the integral of the continuous disk potential
against the actual empirical zero measure. No singular pointwise-potential limit is used. -/
theorem polynomialLogPotential_diskAverage_eq_zeroMeasure (N : Size) {p : Polynomial ℂ}
    (hp : p.Monic) (b : ℂ) (R : ℝ) (hR : 0 < R) :
    (Real.pi * R ^ 2)⁻¹ * (∫ z in ball b R, polynomialLogPotential N p z) =
      ∫ w, diskLogPotential R (w - b) ∂zeroMeasure N p := by
  have he : (∫ z in ball b R, polynomialLogPotential N p z) =
      (N : ℝ)⁻¹ * (∫ z in ball b R, rootLogSum p z) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_restrict_of_ae (polynomialLogPotential_eq_rootLogSum_ae N hp))
  rw [he, integral_rootLogSum_ball, integral_real_zeroMeasure]
  simp_rw [integral_ball_log_norm_sub_eq_diskLogPotential _ b R hR]
  rw [Multiset.sum_map_mul_left]
  have hn : Real.pi * R ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne')
  field_simp

/-- Exact Jensen lower bound expressed as the bounded-below continuous zero-measure test. -/
theorem planarShiftedPolynomialNormSq_ge_disk_zeroMeasure
    (N : Size) (v : ℝ) (c a : ℂ) (hc : ‖c‖ < v)
    {p : Polynomial ℂ} (hp : p.Monic) (b : ℂ) (R : ℝ) (hR : 0 < R) :
    ((N : ℝ) * R ^ 2 / Real.sqrt (v ^ 2 - ‖c‖ ^ 2)) *
      Real.exp ((N : ℝ) * (2 * (∫ w, diskLogPotential R (w - b) ∂zeroMeasure N p) -
        (Real.pi * R ^ 2)⁻¹ * (∫ z in ball b R, ellipticScalarQuadratic v c a z))) ≤
      planarShiftedPolynomialNormSq N v c a p := by
  have hh := planarShiftedPolynomialNormSq_ge_disk_normalized N v c a hc hp b R hR
  rw [mul_assoc 2, polynomialLogPotential_diskAverage_eq_zeroMeasure N hp b R hR] at hh
  exact hh

/-- Literal Portmanteau liminf for the actual normalized polynomial disk averages. -/
theorem Weakly.integral_diskLogPotential_le_liminf_polynomialDiskAverage
    {ι : Type*} {l : Filter ι} (N : ι → Size) (p : ι → Polynomial ℂ)
    (hp : ∀ i, (p i).Monic) (hdegree : ∀ i, (p i).natDegree = (N i : ℕ))
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (hw : Weakly l (fun i => zeroMeasure (N i) (p i)) μ)
    (b : ℂ) (R : ℝ) (hR : 0 < R) :
    (((∫ w, diskLogPotential R (w - b) ∂μ) : ℝ) : EReal) ≤
      Filter.liminf (fun i => (((Real.pi * R ^ 2)⁻¹ *
        (∫ z in ball b R, polynomialLogPotential (N i) (p i) z) : ℝ) : EReal)) l := by
  simpa only [polynomialLogPotential_diskAverage_eq_zeroMeasure _ (hp _) b R hR] using
    hw.integral_diskLogPotential_le_liminf_zeroMeasure N p hdegree hμ b R hR

end HeatFlow
