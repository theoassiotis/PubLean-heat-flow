module

public import HeatFlow.RegularizedLogBounds
public import Mathlib.Order.Filter.AtTopBot.Archimedean

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional scalar reduction behind the source's determinant estimate.
The transport and exponential-moment inequalities are explicit inputs. No Gaussian
concentration, eigenvalue perturbation, or determinant identification is asserted here. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped Topology ENNReal

namespace HeatFlow

/-- Reduce a nonnegative random quantity dominated by `exp(2F)` to the source's
weighted exponential bound. The displayed exponential-moment bound remains an input. -/
theorem weighted_expectation_bound_of_exponentialMoment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D F : Ω → ℝ)
    (hDmeas : AEStronglyMeasurable D P) (hDnonneg : ∀ᵐ ω ∂P, 0 ≤ D ω)
    (hDle : ∀ᵐ ω ∂P, D ω ≤ Real.exp (2 * F ω))
    (hExpInt : Integrable (fun ω => Real.exp (2 * F ω)) P)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hK : IsCompact μ.support) (C : ℝ) (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (d : ℝ) (htransport : LipschitzIntegralTransportBound μ ν d)
    (hfirst : Integrable (fun x : ℝ => x) ν) (N : Size) (s T : ℝ) (z : ℂ)
    (hExp : (∫ ω, Real.exp (2 * F ω) ∂P) ≤
      Real.exp (2 * ((N : ℕ) : ℝ) * (∫ y, regularizedRealLogKernel T z y ∂ν) +
        2 * s * Real.exp (2 * T))) :
    (∫ ω, D ω * Real.exp (-2 * ((N : ℕ) : ℝ) * logPotential μ z) ∂P) ≤
      Real.exp (2 * ((N : ℕ) : ℝ) *
        (Real.exp T * d + 2 * C * Real.exp (-T) + s * Real.exp (2 * T) / ((N : ℕ) : ℝ))) := by
  have hDint : Integrable D P := hExpInt.mono' hDmeas
    ((hDnonneg.and hDle).mono fun ω h => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
  have hED := integral_mono_ae hDint hExpInt hDle
  have hI := integral_regularizedLog_le_logPotential μ ν hK C hC hμ d htransport hfirst T z
  have hn : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
  calc
    _ = (∫ ω, D ω ∂P) * Real.exp (-2 * ((N : ℕ) : ℝ) * logPotential μ z) := integral_mul_const _ _
    _ ≤ (∫ ω, Real.exp (2 * F ω) ∂P) *
        Real.exp (-2 * ((N : ℕ) : ℝ) * logPotential μ z) :=
      mul_le_mul_of_nonneg_right hED (Real.exp_pos _).le
    _ ≤ Real.exp (2 * ((N : ℕ) : ℝ) * (∫ y, regularizedRealLogKernel T z y ∂ν) +
        2 * s * Real.exp (2 * T)) * Real.exp (-2 * ((N : ℕ) : ℝ) * logPotential μ z) :=
      mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le
    _ = Real.exp (2 * ((N : ℕ) : ℝ) *
        ((∫ y, regularizedRealLogKernel T z y ∂ν) - logPotential μ z) + 2 * s * Real.exp (2 * T)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (2 * ((N : ℕ) : ℝ) *
        (Real.exp T * d + 2 * C * Real.exp (-T)) + 2 * s * Real.exp (2 * T)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = Real.exp (2 * ((N : ℕ) : ℝ) *
        (Real.exp T * d + 2 * C * Real.exp (-T) + s * Real.exp (2 * T) / ((N : ℕ) : ℝ))) := by
      congr 1
      field_simp

/-- First choose a fixed cutoff for the tolerance, then let matrix size tend to infinity.
No rate for `d_N → 0`, or joint choice of cutoff and size, is assumed. -/
theorem exists_cutoff_eventually_error_le (d : Size → ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (C s ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ N : Size in atTop,
      Real.exp T * d N + 2 * C * Real.exp (-T) +
        s * Real.exp (2 * T) / ((N : ℕ) : ℝ) ≤ ε := by
  have htail : Tendsto (fun T : ℝ => 2 * C * Real.exp (-T)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * C)
  obtain ⟨T, hT, hTε⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htail.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hinv : Tendsto (fun N : Size => (((N : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp tendsto_PNat_val_atTop_atTop
  have hrest : Tendsto (fun N : Size => Real.exp T * d N +
      s * Real.exp (2 * T) / ((N : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      (hd.const_mul (Real.exp T)).add (hinv.const_mul (s * Real.exp (2 * T)))
  refine ⟨T, hT, ?_⟩
  filter_upwards [hrest.eventually (gt_mem_nhds (half_pos hε))] with N hN
  linarith

/-- A uniform conditional exponential estimate gives the source's subexponential conclusion.
The hypothesis is intended to be supplied by the preceding explicit moment reduction. -/
theorem eventually_uniform_exp_bound (d : Size → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (C s : ℝ) (A : Size → ℂ → ℝ)
    (hbound : ∀ (N : Size) (T : ℝ), 0 ≤ T → ∀ z : ℂ,
      A N z ≤ Real.exp (2 * ((N : ℕ) : ℝ) *
        (Real.exp T * d N + 2 * C * Real.exp (-T) +
          s * Real.exp (2 * T) / ((N : ℕ) : ℝ))))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : Size in atTop, ∀ z : ℂ, A N z ≤ Real.exp (2 * ((N : ℕ) : ℝ) * ε) := by
  obtain ⟨T, hT, herror⟩ := exists_cutoff_eventually_error_le d hd C s ε hε
  filter_upwards [herror] with N hN z
  exact (hbound N T hT z).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hN (by positivity)))

/-- Full conditional uniform subexponential estimate on a common probability space.
No independence or rate across matrix sizes is imposed. All transport and
exponential-moment inputs remain explicit. -/
theorem eventually_weighted_expectation_le_exp_of_inputs
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Measure ℝ) (ν : Size → Measure ℝ) [IsFiniteMeasure μ]
    [∀ N, IsFiniteMeasure (ν N)] (hK : IsCompact μ.support)
    (C : ℝ) (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • (volume : Measure ℝ))
    (d : Size → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (htransport : ∀ N, LipschitzIntegralTransportBound μ (ν N) (d N))
    (hfirst : ∀ N, Integrable (fun x : ℝ => x) (ν N)) (s : ℝ)
    (D : Size → ℂ → Ω → ℝ) (F : Size → ℝ → ℂ → Ω → ℝ)
    (hDmeas : ∀ N z, AEStronglyMeasurable (D N z) P)
    (hDnonneg : ∀ N z, ∀ᵐ ω ∂P, 0 ≤ D N z ω)
    (hDle : ∀ N T, 0 ≤ T → ∀ z, ∀ᵐ ω ∂P, D N z ω ≤ Real.exp (2 * F N T z ω))
    (hExpInt : ∀ N T, 0 ≤ T → ∀ z, Integrable (fun ω => Real.exp (2 * F N T z ω)) P)
    (hExp : ∀ N T, 0 ≤ T → ∀ z,
      (∫ ω, Real.exp (2 * F N T z ω) ∂P) ≤
        Real.exp (2 * ((N : ℕ) : ℝ) * (∫ y, regularizedRealLogKernel T z y ∂ν N) +
          2 * s * Real.exp (2 * T))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : Size in atTop, ∀ z : ℂ,
      (∫ ω, D N z ω * Real.exp (-2 * ((N : ℕ) : ℝ) * logPotential μ z) ∂P) ≤
        Real.exp (2 * ((N : ℕ) : ℝ) * ε) := by
  apply eventually_uniform_exp_bound d hd C s _ _ ε hε
  intro N T hT z
  exact weighted_expectation_bound_of_exponentialMoment P (D N z) (F N T z)
    (hDmeas N z) (hDnonneg N z) (hDle N T hT z) (hExpInt N T hT z)
    μ (ν N) hK C hC hμ (d N) (htransport N) (hfirst N) N s T z (hExp N T hT z)

end HeatFlow
