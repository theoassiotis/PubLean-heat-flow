module

public import HeatFlow.EllipticPolynomialEnsemble
public import HeatFlow.SummableTails
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.PSeries
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Stirling normalization and summable Markov tails for positive matrix sizes. -/

@[expose] public section
noncomputable section
open Filter Real
open scoped Topology Asymptotics ENNReal
namespace HeatFlow

/-- The positive dimensions tend to infinity as real numbers. -/
theorem tendsto_real_size_atTop : Tendsto (fun N : Size => ((N : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

theorem tendsto_sqrt_div_size :
    Tendsto (fun N : Size => Real.sqrt ((N : ℕ) : ℝ) / ((N : ℕ) : ℝ)) atTop (𝓝 0) := by
  simp_rw [Real.sqrt_div_self]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_real_size_atTop)

theorem tendsto_log_div_size :
    Tendsto (fun N : Size => Real.log ((N : ℕ) : ℝ) / ((N : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  simpa only [Real.rpow_one, Function.comp_def] using h.comp tendsto_real_size_atTop

/-- Exact logarithmic norm factor, before taking limits. -/
theorem log_ellipticHermiteNormSq_top_stirling (N : Size) :
    Real.log (ellipticHermiteNormSq N (N : ℕ)) =
      Real.log (Stirling.stirlingSeq (N : ℕ)) +
        (1/2 : ℝ) * Real.log (2 * ((N : ℕ) : ℝ)) - ((N : ℕ) : ℝ) := by
  have hn : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  have h := Stirling.log_stirlingSeq_formula (N : ℕ)
  rw [Real.log_div hn (Real.exp_ne_zero _), Real.log_exp] at h
  rw [ellipticHermiteNormSq, Real.log_div (by positivity) (pow_ne_zero _ hn), Real.log_pow]
  linarith

/-- The precise exponential-scale Stirling limit used for the planar weighted norm. -/
theorem tendsto_log_ellipticHermiteNormSq_top :
    Tendsto (fun N : Size => Real.log (ellipticHermiteNormSq N (N : ℕ)) / ((N : ℕ) : ℝ))
      atTop (𝓝 (-1)) := by
  have hN := tendsto_real_size_atTop
  have hinv : Tendsto (fun N : Size => (((N : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  have hseq : Tendsto (fun N : Size => Stirling.stirlingSeq (N : ℕ)) atTop (𝓝 (Real.sqrt Real.pi)) := by
    simpa only [Function.comp_def] using Stirling.tendsto_stirlingSeq_sqrt_pi.comp tendsto_PNat_val_atTop_atTop
  have hlogseq := hseq.log (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hst : Tendsto (fun N : Size => Real.log (Stirling.stirlingSeq (N : ℕ)) / ((N : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hlogseq.mul hinv
  have hlog2 : Tendsto (fun N : Size => Real.log (2 * ((N : ℕ) : ℝ)) / ((N : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := (hinv.const_mul (Real.log 2)).add tendsto_log_div_size
    convert h using 1
    · funext N
      have hn : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
      rw [Real.log_mul (by norm_num) hn, add_div]
      ring
    · simp
  have h : Tendsto (fun N : Size => Real.log (Stirling.stirlingSeq (N : ℕ)) / ((N : ℕ) : ℝ) + (1/2 : ℝ)*(Real.log (2*((N : ℕ):ℝ))/((N : ℕ):ℝ)) - 1) atTop (𝓝 (0 + (1/2 : ℝ)*0 - 1)) :=
    (hst.add (hlog2.const_mul (1/2 : ℝ))).sub tendsto_const_nhds
  convert h using 1
  · funext N
    have hn : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
    rw [log_ellipticHermiteNormSq_top_stirling]
    field_simp
  · norm_num

/-- The subexponential tail used in the source's Markov--Borel--Cantelli step is summable. -/
theorem summable_exp_neg_sqrt_succ :
    Summable (fun n : ℕ => Real.exp (-Real.sqrt (((n+1 : ℕ) : ℝ)))) := by
  have hn : Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ))) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    exact_mod_cast Nat.le_succ n
  have hs := Real.tendsto_sqrt_atTop.comp hn
  have ho := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1) (-4)).isBigO.comp_tendsto hs
  have ho' : (fun n : ℕ => Real.exp (-Real.sqrt (((n+1 : ℕ) : ℝ)))) =O[atTop]
      (fun n : ℕ => 1 / |(n : ℝ)+1|^(2 : ℝ)) := by
    convert ho using 1
    · funext n
      simp
    · funext n
      change 1 / |(n : ℝ)+1|^(2 : ℝ) = (Real.sqrt (((n+1 : ℕ) : ℝ)))^(-4 : ℝ)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
  exact summable_of_isBigO_nat
    ((Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)) ho'

/-- Exact ENNReal summability for marginal probability bounds. -/
theorem tsum_ofReal_exp_neg_sqrt_succ_ne_top :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-Real.sqrt (((n+1 : ℕ) : ℝ))))) ≠ ∞ :=
  summable_exp_neg_sqrt_succ.tsum_ofReal_ne_top

end HeatFlow
