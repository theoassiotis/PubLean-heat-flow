module

public import HeatFlow.ZeroMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual normalized logarithmic polynomial potentials, with root multiplicities.
Pointwise factorization is asserted away from roots; its planar version is AE. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Real Set Filter
open scoped Topology ENNReal

namespace HeatFlow

/-- The source's normalized logarithmic polynomial, with the library value log(0)=0. -/
def polynomialLogPotential (N : Size) (p : Polynomial ℂ) (z : ℂ) : ℝ :=
  ((N : ℕ) : ℝ)⁻¹ * Real.log ‖p.eval z‖

/-- The finite root sum retains algebraic multiplicities. -/
def rootLogSum (p : Polynomial ℂ) (z : ℂ) : ℝ :=
  (p.roots.map (fun w => Real.log ‖z - w‖)).sum

private theorem log_norm_multiset_prod_sub (s : Multiset ℂ) (z : ℂ)
    (hz : ∀ w ∈ s, z ≠ w) :
    Real.log ‖(s.map (fun w => z - w)).prod‖ = (s.map (fun w => Real.log ‖z - w‖)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : z - a ≠ 0 := sub_ne_zero.mpr (hz a (by simp))
    have hs : ∀ w ∈ s, z ≠ w := fun w hw => hz w (by simp [hw])
    have hp : (s.map (fun w => z - w)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro hu
      obtain ⟨w, hw, he⟩ := Multiset.mem_map.mp hu
      exact hs w hw (sub_eq_zero.mp he)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hp), ih hs]

/-- Monic factorization gives the log-root sum at every nonzero polynomial value. -/
theorem log_norm_eval_eq_rootLogSum {p : Polynomial ℂ} (hp : p.Monic) {z : ℂ}
    (hz : p.eval z ≠ 0) : Real.log ‖p.eval z‖ = rootLogSum p z := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp]
  apply log_norm_multiset_prod_sub
  intro w hw hzw
  have hwroot := (Polynomial.mem_roots hp.ne_zero).mp hw
  exact hz (hzw ▸ hwroot)

/-- The exceptional root set has planar area zero. -/
theorem ae_eval_ne_zero (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∀ᵐ z : ℂ ∂volume, p.eval z ≠ 0 := by
  have hnull := (Polynomial.finite_setOfPred_isRoot hp).measure_zero (volume : Measure ℂ)
  simpa only [ae_iff, Polynomial.IsRoot, mem_ofPred_eq, not_not] using hnull

/-- The source log-root identity holds almost everywhere for planar area. -/
theorem polynomialLogPotential_eq_rootLogSum_ae (N : Size) {p : Polynomial ℂ} (hp : p.Monic) :
    polynomialLogPotential N p =ᵐ[volume] (fun z => ((N : ℕ) : ℝ)⁻¹ * rootLogSum p z) := by
  filter_upwards [ae_eval_ne_zero p hp.ne_zero] with z hz
  exact congrArg (fun a : ℝ => ((N : ℕ) : ℝ)⁻¹ * a) (log_norm_eval_eq_rootLogSum hp hz)

private theorem abs_log_le_self_add_inv (r : ℝ) (hr : 0 ≤ r) :
    |Real.log r| ≤ r + r⁻¹ := by
  by_cases hzero : r = 0
  · simp [hzero]
  have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hzero)
  rcases le_total 1 r with hlarge | hsmall
  · rw [abs_of_nonneg (Real.log_nonneg hlarge)]
    linarith [Real.log_le_sub_one_of_pos hpos, inv_nonneg.mpr hr]
  · rw [abs_of_nonpos (Real.log_nonpos hr hsmall)]
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hi
    linarith

/-- The logarithmic pole is locally L1 for actual planar Lebesgue area. -/
theorem locallyIntegrable_log_norm_complex :
    LocallyIntegrable (fun z : ℂ => Real.log ‖z‖) (volume : Measure ℂ) := by
  have hi : LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) (volume : Measure ℂ) := by
    apply locallyIntegrable_of_norm_le_rpow
      (by simp [Complex.finrank_real_complex]) (α := 1) (C := 1)
    · norm_num [Complex.finrank_real_complex]
    · apply ae_of_all
      intro z
      simp [Real.rpow_neg_one]
    · fun_prop
  have hn : LocallyIntegrable (fun z : ℂ => ‖z‖) (volume : Measure ℂ) := continuous_norm.locallyIntegrable
  apply (hn.add hi).mono ((Real.measurable_log.comp measurable_norm).aestronglyMeasurable)
  apply ae_of_all
  intro z
  simpa only [Function.comp_apply, Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg z) (inv_nonneg.mpr (norm_nonneg z)))] using
    abs_log_le_self_add_inv ‖z‖ (norm_nonneg z)

/-- Every translated logarithmic pole is locally L1 for planar area. -/
theorem locallyIntegrable_log_norm_sub_complex (w : ℂ) :
    LocallyIntegrable (fun z : ℂ => Real.log ‖z - w‖) (volume : Measure ℂ) := by
  have hmap : Measure.map (Homeomorph.addRight (-w)) (volume : Measure ℂ) = volume :=
    (measurePreserving_add_right (volume : Measure ℂ) (-w)).map_eq
  have hh := (locallyIntegrable_map_homeomorph (Homeomorph.addRight (-w))).mp
    (hmap.symm ▸ locallyIntegrable_log_norm_complex)
  change LocallyIntegrable (fun z : ℂ => Real.log ‖z + -w‖) volume at hh
  simpa only [sub_eq_add_neg] using hh

/-- A finite root sum is locally integrable, including repeated roots. -/
theorem locallyIntegrable_rootLogSum (p : Polynomial ℂ) :
    LocallyIntegrable (rootLogSum p) (volume : Measure ℂ) := by
  have hh (s : Multiset ℂ) :
      LocallyIntegrable (fun z : ℂ => (s.map (fun w => Real.log ‖z - w‖)).sum) volume := by
    induction s using Multiset.induction_on with
    | empty => simpa using (locallyIntegrable_zero : LocallyIntegrable (fun _ : ℂ => (0 : ℝ)) volume)
    | cons w s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      change LocallyIntegrable ((fun z : ℂ => Real.log ‖z - w‖) +
        (fun z => (s.map (fun w => Real.log ‖z - w‖)).sum)) volume
      exact (locallyIntegrable_log_norm_sub_complex w).add ih
  exact hh p.roots

/-- The actual normalized log-polynomial belongs to local L1. -/
theorem locallyIntegrable_polynomialLogPotential (N : Size) {p : Polynomial ℂ} (hp : p.Monic) :
    LocallyIntegrable (polynomialLogPotential N p) (volume : Measure ℂ) := by
  have hh := (locallyIntegrable_rootLogSum p).smul (((N : ℕ) : ℝ)⁻¹)
  exact hh.congr (polynomialLogPotential_eq_rootLogSum_ae N hp).symm

/-- In particular, the source logarithm is genuinely integrable on every compact region. -/
theorem integrableOn_polynomialLogPotential_compact (N : Size) {p : Polynomial ℂ} (hp : p.Monic)
    {K : Set ℂ} (hK : IsCompact K) : IntegrableOn (polynomialLogPotential N p) K volume :=
  (locallyIntegrable_polynomialLogPotential N hp).integrableOn_isCompact hK

private theorem integrable_multiset_dirac (s : Multiset ℂ) (f : ℂ → ℝ) :
    Integrable f (s.map (fun w => Measure.dirac w)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, integrable_add_measure]
    exact ⟨integrable_dirac (by simp), ih⟩

private theorem integral_multiset_dirac (s : Multiset ℂ) (f : ℂ → ℝ) :
    (∫ w, f w ∂(s.map (fun w => Measure.dirac w)).sum) = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_multiset_dirac s f), integral_dirac, ih]

/-- The zero-measure logarithmic integral is exactly the multiplicity-preserving root sum,
even at roots under the library convention log(0)=0. -/
theorem integral_log_norm_zeroMeasure (N : Size) (p : Polynomial ℂ) (z : ℂ) :
    (∫ w, Real.log ‖z - w‖ ∂zeroMeasure N p) = ((N : ℕ) : ℝ)⁻¹ * rootLogSum p z := by
  rw [zeroMeasure, integral_smul_measure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [integral_multiset_dirac]
  rfl

/-- The normalized logarithmic polynomial equals the potential of its empirical
zero measure almost everywhere, with algebraic multiplicities. -/
theorem polynomialLogPotential_eq_zeroMeasure_potential_ae (N : Size) {p : Polynomial ℂ} (hp : p.Monic) :
    polynomialLogPotential N p =ᵐ[volume] (fun z => ∫ w, Real.log ‖z - w‖ ∂zeroMeasure N p) := by
  simpa only [integral_log_norm_zeroMeasure] using polynomialLogPotential_eq_rootLogSum_ae N hp

end HeatFlow
