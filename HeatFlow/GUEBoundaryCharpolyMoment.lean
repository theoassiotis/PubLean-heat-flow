module

public import HeatFlow.EllipticActualCharpolyMoment
public import HeatFlow.GaussianMatrixHeatTransferGeneral
public import HeatFlow.ConditionalGinibre
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact canonical GUE characteristic-polynomial moment at the closed covariance endpoint. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped Topology BigOperators ENNReal

namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Fixed polynomial evaluation is continuous in the finite heat parameter. -/
theorem continuous_heat_eval (N : Size) (p : Polynomial ℂ) (z : ℂ) :
    Continuous (fun t : ℂ => (heat N t p).eval z) := by
  unfold heat
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  fun_prop

private theorem allFiniteLp_iterate_derivative_eval {P : Measure Ω}
    (q : Ω → Polynomial ℂ) (d : ℕ) (hd : ∀ ω, (q ω).natDegree ≤ d)
    (hc : ∀ k, AllFiniteLp P (fun ω => (q ω).coeff k)) (m : ℕ) (z : ℂ) :
    AllFiniteLp P (fun ω => ((derivative^[m]) (q ω)).eval z) := by
  have he (ω : Ω) := Polynomial.eval_eq_sum_range'
    (show ((derivative^[m]) (q ω)).natDegree < d+1 from
      ((Polynomial.natDegree_iterate_derivative _ _).trans (Nat.sub_le _ _)).trans_lt (Nat.lt_succ_of_le (hd ω))) z
  simp_rw [he, Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  apply AllFiniteLp.finset_sum
  intro k _ p hp
  exact ((hc (k+m) p hp).const_mul _).mul_const _

private theorem tendsto_integral_norm_sq_sum
    {ι : Type*} (s : Finset ι) {P : Measure Ω}
    (f : ι → Ω → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 P)
    (a : ℕ → ι → ℂ) (a₀ : ι → ℂ) (ha : ∀ i ∈ s, Tendsto (fun n => a n i) atTop (𝓝 (a₀ i)))
    (B : ι → ℝ) (hB : ∀ n i, i ∈ s → ‖a n i‖ ≤ B i) :
    Tendsto (fun n => ∫ ω, ‖∑ i ∈ s, a n i*f i ω‖^2 ∂P) atTop
      (𝓝 (∫ ω, ‖∑ i ∈ s, a₀ i*f i ω‖^2 ∂P)) := by
  have hm : MemLp (fun ω => ∑ i ∈ s, B i * ‖f i ω‖) 2 P :=
    memLp_finsetSum s (fun i hi => (hf i hi).norm.const_mul (B i))
  have hi := hm.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  apply tendsto_integral_of_dominated_convergence (fun ω => ‖∑ i ∈ s, B i*‖f i ω‖‖^2)
  · intro n
    exact ((memLp_finsetSum s (fun i hi => (hf i hi).const_mul (a n i))).aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  · exact hi
  · intro n
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    calc
      _ ≤ ∑ i ∈ s, ‖a n i*f i ω‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, B i*‖f i ω‖ := Finset.sum_le_sum fun i hi => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB n i hi) (norm_nonneg _)
      _ ≤ _ := le_abs_self _
  · apply ae_of_all
    intro ω
    exact (tendsto_finsetSum s fun i hi => (ha i hi).mul_const (f i ω)).norm.pow 2

/-- Actual second moments of finite polynomial heat vary continuously at zero along a bounded sequence. -/
theorem tendsto_integral_heat_eval_norm_sq_zero {P : Measure Ω}
    (N : Size) (q : Ω → Polynomial ℂ) (d : ℕ) (hd : ∀ ω, (q ω).natDegree ≤ d)
    (hc : ∀ k, AllFiniteLp P (fun ω => (q ω).coeff k)) (z : ℂ)
    (t : ℕ → ℂ) (ht : Tendsto t atTop (𝓝 0)) (hbound : ∀ n, ‖t n‖ ≤ 1) :
    Tendsto (fun n => ∫ ω, ‖(heat N (t n) (q ω)).eval z‖^2 ∂P) atTop
      (𝓝 (∫ ω, ‖(q ω).eval z‖^2 ∂P)) := by
  let s := Finset.range (d/2+1)
  let f (k : ℕ) (ω : Ω) := ((derivative^[2*k]) (q ω)).eval z
  let a (u : ℂ) (k : ℕ) := (u/(2*(N:ℕ):ℂ))^k/(k.factorial:ℂ)
  have he (u : ℂ) (ω : Ω) : (heat N u (q ω)).eval z = ∑ k ∈ s, a u k*f k ω := by
    rw [heat_eq_sum_range N u (q ω) (d/2+1)
      (Nat.add_le_add_right (Nat.div_le_div_right (hd ω)) 1)]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rfl
  have hh := tendsto_integral_norm_sq_sum s f
    (fun k _ => allFiniteLp_iterate_derivative_eval q d hd hc (2*k) z 2 (by norm_num))
    (fun n k => a (t n) k) (a 0)
    (fun k _ => ((ht.div_const _).pow k).div_const _)
    (fun k => ‖a 1 k‖) (fun n k _ => by
      have hfac : a (t n) k = (t n)^k*a 1 k := by dsimp only [a]; ring
      rw [hfac, norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hbound n)))
  simpa only [← he, heat_zero_time] using hh

/-- Exact finite characteristic-polynomial moment at the Hermitian covariance endpoint.
Only the Gaussian law is assumed; all coefficient domination is intrinsic. -/
theorem EllipticGaussian.integral_charpoly_norm_sq_boundary_one
    {P : Measure Ω} {N : Size} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 1 A) (z : ℂ) :
    (∫ ω, ‖(A ω).charpoly.eval z‖^2 ∂P) =
      ellipticHermiteNormSq N (N:ℕ) * ∑ k : Fin ((N:ℕ)+1),
        ‖(heatHermite N 1 k).eval z‖^2 / ellipticHermiteNormSq N k := by
  let δ (n : ℕ) : ℝ := (((n+1:ℕ):ℝ))⁻¹
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδle (n : ℕ) : δ n ≤ 1 := by
    apply (inv_le_one₀ (by positivity)).mpr
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (((n+1:ℕ):ℝ))⁻¹) atTop (𝓝 0)
    exact tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  let c (n : ℕ) : ℂ := ((1-δ n : ℝ):ℂ)
  have hc (n : ℕ) : ‖c n‖ < 1 := by
    change ‖((1-δ n : ℝ):ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hδle n))]
    linarith [hδpos n]
  have hclim : Tendsto c atTop (𝓝 (1:ℂ)) := by
    have hreal : Tendsto (fun n => 1-δ n) atTop (𝓝 (1:ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hδ
    change Tendsto (Complex.ofReal ∘ (fun n => 1-δ n)) atTop (𝓝 ((1:ℝ):ℂ))
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hcoeff (k : ℕ) : AllFiniteLp P (fun ω => (A ω).charpoly.coeff k) := by
    simpa only [zero_add] using hA.allFiniteLp_charpoly_coeff (0:Mat N) k
  have hδc : Tendsto (fun n => ((δ n : ℝ):ℂ)) atTop (𝓝 0) := by
    change Tendsto (Complex.ofReal ∘ δ) atTop (𝓝 ((0:ℝ):ℂ))
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hδ
  have hleft := tendsto_integral_heat_eval_norm_sq_zero N (fun ω => (A ω).charpoly) (N:ℕ)
    (fun ω => by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact le_rfl)
    hcoeff z (fun n => ((δ n : ℝ):ℂ)) hδc (fun n => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hδpos n).le]
      exact hδle n)
  have he (n : ℕ) : (∫ ω, ‖(heat N ((δ n:ℝ):ℂ) (A ω).charpoly).eval z‖^2 ∂P) =
      ellipticHermiteNormSq N (N:ℕ) * ∑ k : Fin ((N:ℕ)+1),
        ‖(heatHermite N (c n) k).eval z‖^2 / ellipticHermiteNormSq N k := by
    have hB := ellipticGaussianMatrix_elliptic N 1 (c n) zero_le_one (hc n).le
    have hh := hA.integral_covarianceHeat_charpoly_norm_sq_eq hB (0:Mat N) z
    simp only [covarianceHeat, zero_add] at hh
    have hcδ : (1:ℂ)-c n = ((δ n:ℝ):ℂ) := by dsimp only [c]; push_cast; ring
    rw [hcδ] at hh
    exact hh.trans (hB.charpoly_secondMoment (hc n) z).2
  have hcont : Continuous (fun c : ℂ => ellipticHermiteNormSq N (N:ℕ) *
      ∑ k : Fin ((N:ℕ)+1), ‖(heatHermite N c k).eval z‖^2 / ellipticHermiteNormSq N k) := by
    apply continuous_const.mul
    apply continuous_finsetSum
    intro k _
    exact (((continuous_heat_eval N (X^(k:ℕ)) z).comp continuous_neg).norm.pow 2).div_const _
  have hright := hcont.continuousAt.tendsto.comp hclim
  simp_rw [he] at hleft
  exact tendsto_nhds_unique hleft hright

/-- The literal canonical GUE moment has the exact finite Hermite-kernel formula. -/
theorem GUESecondMoment_eq_hermite_kernel (N : Size) (z : ℂ) :
    Conditional.GUESecondMoment N z = ellipticHermiteNormSq N (N:ℕ) *
      ∑ k : Fin ((N:ℕ)+1), ‖(heatHermite N 1 k).eval z‖^2 / ellipticHermiteNormSq N k :=
  (finiteGUE_elliptic N 1 zero_le_one).integral_charpoly_norm_sq_boundary_one z

end HeatFlow
