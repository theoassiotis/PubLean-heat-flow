module

public import HeatFlow.GaussianPolynomialMoments
public import HeatFlow.HeatBasic

/-!
Finite polynomial Parseval formulas for the circular complex Gaussian law.
These are consequences of the checked circular monomial moments, covering
only the `c = 0` specialization of arXiv:2608.05185v2, Eq. (18).
-/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial
open scoped ENNReal NNReal

namespace HeatFlow

private theorem eval_mul_star_eval_eq_sum (p q : Polynomial ℂ) (m : ℕ)
    (hp : p.natDegree < m) (hq : q.natDegree < m) (z : ℂ) :
    p.eval z * star (q.eval z) =
      ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
        (p.coeff k * star (q.coeff l)) * (z ^ k * star (z ^ l)) := by
  rw [Polynomial.eval_eq_sum_range' hp z, Polynomial.eval_eq_sum_range' hq z,
    star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [star_mul]
  ring

/-- Products of polynomial evaluations and their conjugates are integrable. -/
theorem integrable_circularGaussian_polynomial_mul_star (ρ : ℝ≥0) (p q : Polynomial ℂ) :
    Integrable (fun z : ℂ => p.eval z * star (q.eval z)) (circularGaussian ρ) := by
  let m := p.natDegree + q.natDegree + 1
  have hp : p.natDegree < m := by dsimp [m]; omega
  have hq : q.natDegree < m := by dsimp [m]; omega
  simp_rw [eval_mul_star_eval_eq_sum p q m hp hq]
  apply integrable_finsetSum
  intro k _
  apply integrable_finsetSum
  intro l _
  exact (integrable_circularGaussian_monomial ρ k l).const_mul _

theorem integrable_circularGaussian_polynomial (ρ : ℝ≥0) (p : Polynomial ℂ) :
    Integrable (fun z : ℂ => p.eval z) (circularGaussian ρ) := by
  simpa only [Polynomial.eval_one, star_one, mul_one] using
    integrable_circularGaussian_polynomial_mul_star ρ p 1

theorem integrable_circularGaussian_polynomial_norm_sq (ρ : ℝ≥0) (p : Polynomial ℂ) :
    Integrable (fun z : ℂ => ‖p.eval z‖ ^ 2) (circularGaussian ρ) := by
  simpa only [norm_mul, norm_star, ← pow_two] using
    (integrable_circularGaussian_polynomial_mul_star ρ p p).norm

/-- The polynomial Gaussian inner product, with any shared degree cutoff. -/
theorem integral_circularGaussian_polynomial_mul_star_range (ρ : ℝ≥0)
    (p q : Polynomial ℂ) (m : ℕ) (hp : p.natDegree < m) (hq : q.natDegree < m) :
    (∫ z : ℂ, p.eval z * star (q.eval z) ∂circularGaussian ρ) =
      ∑ n ∈ Finset.range m, p.coeff n * star (q.coeff n) *
        (n.factorial : ℂ) * (ρ : ℂ) ^ n := by
  simp_rw [eval_mul_star_eval_eq_sum p q m hp hq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, integral_circularGaussian_monomial]
      simp [mul_ite, hk, mul_assoc]
    · intro l _
      exact (integrable_circularGaussian_monomial ρ k l).const_mul _
  · intro k _
    apply integrable_finsetSum
    intro l _
    exact (integrable_circularGaussian_monomial ρ k l).const_mul _

/-- A fixed finite coefficient formula for the polynomial Gaussian inner product. -/
theorem integral_circularGaussian_polynomial_mul_star (ρ : ℝ≥0) (p q : Polynomial ℂ) :
    (∫ z : ℂ, p.eval z * star (q.eval z) ∂circularGaussian ρ) =
      ∑ n ∈ Finset.range (max p.natDegree q.natDegree + 1),
        p.coeff n * star (q.coeff n) * (n.factorial : ℂ) * (ρ : ℂ) ^ n := by
  apply integral_circularGaussian_polynomial_mul_star_range
  · omega
  · omega

private theorem mul_star_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Parseval's identity for the circular Gaussian polynomial norm, with any degree cutoff. -/
theorem integral_circularGaussian_polynomial_norm_sq_range (ρ : ℝ≥0)
    (p : Polynomial ℂ) (m : ℕ) (hp : p.natDegree < m) :
    (∫ z : ℂ, ‖p.eval z‖ ^ 2 ∂circularGaussian ρ) =
      ∑ n ∈ Finset.range m, ‖p.coeff n‖ ^ 2 * (n.factorial : ℝ) * (ρ : ℝ) ^ n := by
  have h := integral_circularGaussian_polynomial_mul_star_range ρ p p m hp hp
  simp_rw [mul_star_norm_sq] at h
  rw [integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  rfl

/-- Parseval's identity, including the degenerate variance-zero law. -/
theorem integral_circularGaussian_polynomial_norm_sq (ρ : ℝ≥0) (p : Polynomial ℂ) :
    (∫ z : ℂ, ‖p.eval z‖ ^ 2 ∂circularGaussian ρ) =
      ∑ n ∈ Finset.range (p.natDegree + 1),
        ‖p.coeff n‖ ^ 2 * (n.factorial : ℝ) * (ρ : ℝ) ^ n :=
  integral_circularGaussian_polynomial_norm_sq_range ρ p _ (Nat.lt_succ_self _)

/-- Eq. (18) in the circular case: zero-time heat Hermites are monomials. -/
theorem integral_circularGaussian_heat_zero_monomial (N : Size) (ρ : ℝ≥0) (k l : ℕ) :
    (∫ z : ℂ, (heat N 0 (X ^ k)).eval z * star ((heat N 0 (X ^ l)).eval z)
      ∂circularGaussian ρ) =
      if k = l then (k.factorial : ℂ) * (ρ : ℂ) ^ k else 0 := by
  simpa only [heat_zero_time, Polynomial.eval_pow, Polynomial.eval_X] using
    integral_circularGaussian_monomial ρ k l

/-- The paper's circular variance `v/N`, with positive matrix size. -/
theorem integral_circularGaussian_heat_zero_monomial_variance (N : Size)
    (v : ℝ≥0) (k l : ℕ) :
    (∫ z : ℂ, (heat N 0 (X ^ k)).eval z * star ((heat N 0 (X ^ l)).eval z)
      ∂circularGaussian (v / (N : ℕ))) =
      if k = l then (k.factorial : ℂ) * ((v : ℂ) / (N : ℕ)) ^ k else 0 := by
  simpa using integral_circularGaussian_heat_zero_monomial N (v / (N : ℕ)) k l

end HeatFlow
