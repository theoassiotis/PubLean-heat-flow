module

public import HeatFlow.PolynomialDiskPotentialAverage
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace HeatFlow

/-- Every point of the inner set is covered by a full disk of smoothing centres. -/
theorem lintegral_ballAverage_covers_inner {K L : Set ℂ} (hK : MeasurableSet K)
    (R : ℝ) (hcover : ∀ z ∈ K, ball z R ⊆ L) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    volume (ball (0 : ℂ) R) * (∫⁻ z in K, f z) ≤
      ∫⁻ b in L, ∫⁻ z in ball b R, f z := by
  let U : Set (ℂ × ℂ) := {p | dist p.2 p.1 < R}
  let F : ℂ × ℂ → ℝ≥0∞ := U.indicator (f ∘ Prod.snd)
  have hU : MeasurableSet U :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hF : Measurable F := (hf.comp measurable_snd).indicator hU
  have hfst (b : ℂ) :
      (∫⁻ z, F (b, z)) = ∫⁻ z in ball b R, f z := by
    have h : (fun z => F (b, z)) = (ball b R).indicator f := by
      funext z
      by_cases hz : z ∈ ball b R <;> simp [F, U, mem_ball] at hz ⊢ <;> simp [hz]
    rw [h, lintegral_indicator measurableSet_ball]
  have hswap :
      (∫⁻ b in L, ∫⁻ z, F (b, z)) = ∫⁻ z, ∫⁻ b in L, F (b, z) := by
    rw [← lintegral_prod _ hF.aemeasurable, lintegral_prod_symm _ hF.aemeasurable]
  have hsnd (z : ℂ) (hz : z ∈ K) :
      (∫⁻ b in L, F (b, z)) = volume (ball (0 : ℂ) R) * f z := by
    have h : (fun b => F (b, z)) = (ball z R).indicator (fun _ => f z) := by
      funext b
      by_cases hb : b ∈ ball z R
      · have hb' : dist z b < R := (dist_comm b z) ▸ hb
        simp [F, U, hb, hb']
      · have hb' : ¬dist z b < R := (dist_comm b z) ▸ hb
        simp [F, U, hb, hb']
    rw [h, lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr (hcover z hz), lintegral_const, Measure.restrict_apply_univ, mul_comm]
    rw [Complex.volume_ball, Complex.volume_ball]
  rw [← lintegral_const_mul _ hf]
  have hr : (∫⁻ b in L, ∫⁻ z in ball b R, f z) = ∫⁻ z, ∫⁻ b in L, F (b, z) := by
    simp_rw [← hfst]
    exact hswap
  rw [hr]
  calc
    _ = ∫⁻ z in K, ∫⁻ b in L, F (b, z) :=
      setLIntegral_congr_fun hK (fun z hz => (hsnd z hz).symm)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- A uniform upper bound on the disk averages bounds the mass of the
nonnegative deficit on any compact inner set fully covered by smoothing centres. -/
theorem integral_deficit_le_of_diskAverage_le {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (R : ℝ) (hR : 0 < R) (hcover : ∀ z ∈ K, ball z R ⊆ L)
    {f : ℂ → ℝ} (hf : Measurable f) (hfI : LocallyIntegrable f volume)
    (hf0 : ∀ᵐ z ∂volume, 0 ≤ f z) {δ : ℝ} (hδ : 0 ≤ δ)
    (havg : ∀ b ∈ L, (Real.pi * R ^ 2)⁻¹ * (∫ z in ball b R, f z) ≤ δ) :
    (∫ z in K, f z) ≤ δ * (volume L).toReal := by
  let A := Real.pi * R ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have harea : volume (ball (0 : ℂ) R) = ENNReal.ofReal A := by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hR.le]
    have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [hpi, mul_comm, ← ENNReal.ofReal_mul Real.pi_pos.le]
  have hcoin := lintegral_ballAverage_covers_inner hK.isClosed.measurableSet R hcover hf.ennreal_ofReal
  have h0 : (∫⁻ b in L, ∫⁻ z in ball b R, ENNReal.ofReal (f z)) ≤
      ENNReal.ofReal (A * δ) * volume L := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hL.isClosed.measurableSet] with b hb
    have hI : IntegrableOn f (ball b R) volume :=
      (hfI.integrableOn_isCompact (isCompact_closedBall b R)).mono_set ball_subset_closedBall
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_restrict_of_ae hf0)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm A δ]
    apply (div_le_iff₀ hA).1
    simpa only [div_eq_mul_inv, mul_comm] using havg b hb
  have he := hcoin.trans h0
  rw [harea, ← ofReal_integral_eq_lintegral_ofReal (hfI.integrableOn_isCompact hK)
    (ae_restrict_of_ae hf0)] at he
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL.measure_lt_top.ne) he
  have hfK : 0 ≤ ∫ z in K, f z := integral_nonneg_of_ae (ae_restrict_of_ae hf0)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.le, ENNReal.toReal_ofReal hfK,
    ENNReal.toReal_ofReal (mul_nonneg hA.le hδ), mul_assoc] at ht
  exact le_of_mul_le_mul_left ht hA

end HeatFlow
