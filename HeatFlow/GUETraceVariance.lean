module

public import HeatFlow.GUETraceRecursion
import Mathlib.Tactic.Ring

/-! Exact fixed-power finite GUE variances; no all-power or limiting-law assertion. -/
@[expose] public section
noncomputable section
open MeasureTheory MvPolynomial
namespace HeatFlow

/-- The entry expansion of the square of a quadratic trace. -/
theorem trace_pow_two_sq_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A ^ 2) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l,
      A i j * (A j i * A k l * A l k) := by
  rw [pow_two (Matrix.trace (A ^ 2))]
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

/-- The three pairings for two quadratic traces. -/
theorem integral_ellipticCoordinateReassembly_two_quadratic_entries
    (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ ≤ v) (i j k l : Fin (N : ℕ)) :
    (∫ x, ellipticCoordinateReassembly N x i j *
      (ellipticCoordinateReassembly N x j i * ellipticCoordinateReassembly N x k l *
       ellipticCoordinateReassembly N x l k) ∂ellipticCoordinateLaw N v c) =
      (c / (N : ℕ)) ^ 2 *
        (1 + (if i = l ∧ j = k then 1 else 0) + (if i = k ∧ j = l then 1 else 0)) := by
  rw [integral_ellipticCoordinateReassembly_fourfold N v c h]
  congr 1
  simp only [ite_true, mul_one]
  split_ifs <;> grind

theorem integral_ellipticCoordinateReassembly_trace_pow_two_sq
    (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ ≤ v) :
    (∫ x, Matrix.trace ((ellipticCoordinateReassembly N x) ^ 2) ^ 2
      ∂ellipticCoordinateLaw N v c) =
      c ^ 2 * ((N : ℂ) ^ 2 + 2) := by
  have hc (i j : Fin (N : ℕ)) := allFiniteLp_ellipticCoordinateReassembly_entry N v c i j
  have hi (i j k l : Fin (N : ℕ)) : Integrable (fun x =>
      ellipticCoordinateReassembly N x i j * (ellipticCoordinateReassembly N x j i *
      ellipticCoordinateReassembly N x k l * ellipticCoordinateReassembly N x l k))
      (ellipticCoordinateLaw N v c) :=
    ((hc i j).mul (((hc j i).mul (hc k l)).mul (hc l k)) 1 (by norm_num)).integrable (by norm_num)
  simp_rw [trace_pow_two_sq_eq_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi i j k l)]
  simp_rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => hi _ j k l)]
  simp_rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hi _ _ k l)]
  simp_rw [integral_finsetSum _ (fun l _ => hi _ _ _ l),
    integral_ellipticCoordinateReassembly_two_quadratic_entries N v c h]
  simp only [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast N.ne_zero
  field_simp
  ring

/-- Exact two-quadratic-trace moment for every elliptic realization. -/
theorem EllipticGaussian.integral_trace_pow_two_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ}
    {X : Ω → Mat N} (hX : EllipticGaussian P N v c X) :
    (∫ ω, Matrix.trace (X ω ^ 2) ^ 2 ∂P) = c ^ 2 * ((N : ℂ) ^ 2 + 2) := by
  have hm : Measurable (fun A : Mat N => Matrix.trace (A ^ 2) ^ 2) := by fun_prop
  have heq := hX.map_eq
    (ellipticCoordinateReassembly_elliptic N v c hX.norm_covariance_le)
  calc
    _ = ∫ A, Matrix.trace (A ^ 2) ^ 2 ∂P.map X :=
      (integral_map hX.measurable.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ A, Matrix.trace (A ^ 2) ^ 2
        ∂(ellipticCoordinateLaw N v c).map (ellipticCoordinateReassembly N) := by rw [heq]
    _ = _ := (integral_map (ellipticCoordinateReassembly N).continuous.measurable.aemeasurable
      hm.aestronglyMeasurable).trans
      (integral_ellipticCoordinateReassembly_trace_pow_two_sq N v c hX.norm_covariance_le)

/-- Exact centered complex quadratic-trace moment, before the Hermitian real identification. -/
theorem EllipticGaussian.integral_centered_normalized_trace_pow_two_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ}
    {X : Ω → Mat N} (hX : EllipticGaussian P N v c X) :
    (∫ ω, (normalizedPowerTrace N 2 (X ω) - c) ^ 2 ∂P) =
      2 * c ^ 2 / (N : ℂ) ^ 2 := by
  have := hX.isProbabilityMeasure
  have hT := hX.allFiniteLp_trace_pow 2
  have hiT := (hT 1 (by norm_num)).integrable (by norm_num)
  have hiT2 : Integrable (fun ω => Matrix.trace (X ω ^ 2) ^ 2) P := by
    simpa only [pow_two] using (hT.mul hT 1 (by norm_num)).integrable (by norm_num)
  have he (ω : Ω) : (normalizedPowerTrace N 2 (X ω) - c) ^ 2 =
      Matrix.trace (X ω ^ 2) ^ 2 / (N : ℂ) ^ 2 -
        (2 * c / (N : ℂ)) * Matrix.trace (X ω ^ 2) + c ^ 2 := by
    unfold normalizedPowerTrace
    ring
  simp_rw [he]
  have hi1 : Integrable (fun ω => Matrix.trace (X ω ^ 2) ^ 2 / (N : ℂ) ^ 2) P := hiT2.div_const _
  have hi2 : Integrable (fun ω => (2 * c / (N : ℂ)) * Matrix.trace (X ω ^ 2)) P := hiT.const_mul _
  have hi3 : Integrable (fun ω => Matrix.trace (X ω ^ 2) ^ 2 / (N : ℂ) ^ 2 -
      (2 * c / (N : ℂ)) * Matrix.trace (X ω ^ 2)) P := hi1.sub hi2
  rw [integral_add hi3 (integrable_const _),
    integral_sub hi1 hi2, integral_div, integral_const_mul,
    integral_const, probReal_univ, one_smul, hX.integral_trace_pow_two_sq]
  have hm : (∫ ω, Matrix.trace (X ω ^ 2) ∂P) = (N : ℂ) * c := by
    simpa only [zero_add, zero_pow (by norm_num : 2 ≠ 0), Matrix.trace_zero, zero_add] using
      hX.integral_trace_sq_add (0 : Mat N)
  rw [hm]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast N.ne_zero
  field_simp
  ring

/-- Exact real quadratic-trace variance at the Hermitian boundary, including variance zero. -/
theorem EllipticGaussian.integral_variance_normalized_trace_pow_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size} {s : ℝ}
    {X : Ω → Mat N} (hX : EllipticGaussian P N s (s : ℂ) X) :
    (∫ ω, ((Matrix.trace (X ω ^ 2)).re / (N : ℝ) - s) ^ 2 ∂P) =
      2 * s ^ 2 / (N : ℝ) ^ 2 := by
  have := hX.isProbabilityMeasure
  have hT := hX.allFiniteLp_trace_pow 2
  have hZ := (hT.const_mul ((N : ℂ)⁻¹)).add (AllFiniteLp.const P (-(s : ℂ)))
  have hi : Integrable (fun ω => (normalizedPowerTrace N 2 (X ω) - (s : ℂ)) ^ 2) P := by
    simpa only [normalizedPowerTrace, div_eq_mul_inv, sub_eq_add_neg, pow_two, mul_comm] using
      (hZ.mul hZ 1 (by norm_num)).integrable (by norm_num)
  have hae : (fun ω => ((Matrix.trace (X ω ^ 2)).re / (N : ℝ) - s) ^ 2) =ᵐ[P]
      (fun ω => ((normalizedPowerTrace N 2 (X ω) - (s : ℂ)) ^ 2).re) := by
    filter_upwards [hX.ae_isHermitian] with ω hω
    have hr : ((Matrix.trace (X ω ^ 2)).re : ℂ) = Matrix.trace (X ω ^ 2) := by
      apply Complex.conj_eq_iff_re.mp
      change star (Matrix.trace (X ω ^ 2)) = Matrix.trace (X ω ^ 2)
      rw [← Matrix.trace_conjTranspose, (hω.pow 2).eq]
    rw [normalizedPowerTrace, ← hr]
    norm_cast
  rw [integral_congr_ae hae]
  have hr : (∫ ω, ((normalizedPowerTrace N 2 (X ω) - (s : ℂ)) ^ 2).re ∂P) =
      (∫ ω, (normalizedPowerTrace N 2 (X ω) - (s : ℂ)) ^ 2 ∂P).re := integral_re hi
  rw [hr, hX.integral_centered_normalized_trace_pow_two_sq]
  norm_cast

/-- Exact `2s²/N²` quadratic-trace variance on the actual canonical GUE law. -/
theorem integral_finiteGUELaw_variance_normalized_trace_pow_two
    (N : Size) (s : ℝ) (hs : 0 ≤ s) :
    (∫ A : Mat N, ((Matrix.trace (A ^ 2)).re / (N : ℝ) - s) ^ 2 ∂finiteGUELaw N s) =
      2 * s ^ 2 / (N : ℝ) ^ 2 := by
  rw [finiteGUELaw, integral_map (measurable_finiteGUE N s).aemeasurable (by fun_prop)]
  exact (finiteGUE_elliptic N s hs).integral_variance_normalized_trace_pow_two

end HeatFlow
