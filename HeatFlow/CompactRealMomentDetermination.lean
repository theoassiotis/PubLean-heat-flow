module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Polynomial Metric
open scoped Topology

namespace HeatFlow

private theorem integrable_eval_compactSupport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (p : Polynomial ℝ) :
    Integrable p.eval μ := by
  have hi : IntegrableOn p.eval μ.support μ := p.continuous.locallyIntegrable.integrableOn_isCompact hμ
  have hs : ∀ᵐ x : ℝ ∂μ, x ∈ μ.support := μ.support_mem_ae
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

/-- Polynomial tests agree when every ordinary real moment agrees. -/
theorem integral_eval_eq_of_pow_moments {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) (p : Polynomial ℝ) :
    (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [eval_add]
      have h1 := integral_add (integrable_eval_compactSupport μ hμ p) (integrable_eval_compactSupport μ hμ q)
      have h2 := integral_add (integrable_eval_compactSupport ν hν p) (integrable_eval_compactSupport ν hν q)
      rw [h1, h2, hp, hq]
  | monomial n a =>
      simp only [eval_monomial, integral_const_mul, hm]

/-- Compactly supported real probabilities are uniquely determined by their
ordinary moments, by uniform polynomial approximation on a common interval. -/
theorem compactRealMeasure_eq_of_pow_moments {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  obtain ⟨R, hR⟩ := (hμ.union hν).isBounded.subset_closedBall (0 : ℝ)
  have hI (x : ℝ) (hx : x ∈ μ.support ∪ ν.support) : x ∈ Icc (-R) R := by
    have hh := hR hx
    change dist x 0 ≤ R at hh
    rw [Real.dist_eq, sub_zero, abs_le] at hh
    exact hh
  have hsμ : ∀ᵐ x : ℝ ∂μ, x ∈ μ.support := μ.support_mem_ae
  have hsν : ∀ᵐ x : ℝ ∂ν, x ∈ ν.support := ν.support_mem_ae
  have hμI : ∀ᵐ x ∂μ, x ∈ Icc (-R) R := hsμ.mono fun x hx => hI x (Or.inl hx)
  have hνI : ∀ᵐ x ∂ν, x ∈ Icc (-R) R := hsν.mono fun x hx => hI x (Or.inr hx)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let a := ∫ x, f x ∂μ
  let b := ∫ x, f x ∂ν
  change a = b
  by_contra hab
  let ε := |a - b| / 4
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) (by norm_num)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f f.continuous.continuousOn ε hε
  have hcalc (σ : Measure ℝ) [IsProbabilityMeasure σ] (hσ : IsCompact σ.support)
      (hσI : ∀ᵐ x ∂σ, x ∈ Icc (-R) R) :
      |(∫ x, p.eval x ∂σ) - (∫ x, f x ∂σ)| ≤ ε := by
    have hfi : Integrable (fun x => f x) σ := f.integrable
    rw [← integral_sub (integrable_eval_compactSupport σ hσ p) hfi]
    have hbound : ∀ᵐ x ∂σ, ‖p.eval x - f x‖ ≤ ε :=
      hσI.mono fun x hx => (hp x hx).le
    have h := norm_integral_le_of_norm_le_const hbound
    simpa [Real.norm_eq_abs, Measure.real] using h
  let P := ∫ x, p.eval x ∂μ
  have hP : (∫ x, p.eval x ∂ν) = P :=
    (integral_eval_eq_of_pow_moments hμ hν hm p).symm
  have ha : |a - P| ≤ ε := by
    rw [abs_sub_comm]
    exact hcalc μ hμ hμI
  have hb : |P - b| ≤ ε := by
    rw [← hP]
    exact hcalc ν hν hνI
  have h := abs_add_le (a - P) (P - b)
  rw [sub_add_sub_cancel] at h
  dsimp [ε] at ha hb
  linarith [abs_pos.mpr (sub_ne_zero.mpr hab)]

end HeatFlow
