module

public import OV.ParameterFunctions

/-! # Renormalised real-root polynomials as explicit LP functions -/

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

/-- The renormalised polynomial in Proposition 4.6. -/
noncomputable def renormalizedPolynomial {N : ℕ} (x : Tuple N) (c : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((c : ℂ) * z) * x.polynomial z

namespace Tuple

theorem pos_sq_summable {N : ℕ} (x : Tuple N) : Summable (fun i => (x.pos i) ^ 2) := by
  apply summable_of_ne_finset_zero (s := range N)
  intro i hi
  simp only [mem_range, not_lt] at hi
  simp [x.pos_of_ge hi]

theorem neg_sq_summable {N : ℕ} (x : Tuple N) : Summable (fun i => (x.neg i) ^ 2) := by
  apply summable_of_ne_finset_zero (s := range N)
  intro i hi
  simp only [mem_range, not_lt] at hi
  simp [x.neg_of_ge hi]

theorem pos_sq_tsum {N : ℕ} (x : Tuple N) :
    (∑' i, (x.pos i) ^ 2) = ∑ i : Fin N, (x.pos i) ^ 2 := by
  rw [tsum_eq_sum (s := range N) (fun i hi => by
    simp only [mem_range, not_lt] at hi
    simp [x.pos_of_ge hi])]
  exact (Fin.sum_univ_eq_sum_range _ N).symm

theorem neg_sq_tsum {N : ℕ} (x : Tuple N) :
    (∑' i, (x.neg i) ^ 2) = ∑ i : Fin N, (x.neg i) ^ 2 := by
  rw [tsum_eq_sum (s := range N) (fun i hi => by
    simp only [mem_range, not_lt] at hi
    simp [x.neg_of_ge hi])]
  exact (Fin.sum_univ_eq_sum_range _ N).symm

/-- The exact parameter point for exp(c*z)*product(1-z*x_i). -/
noncomputable def toParameters {N : ℕ} (x : Tuple N) (c : ℝ) : Parameters where
  pos := x.pos
  neg := x.neg
  pos_nonneg := x.pos_nonneg
  neg_nonneg := x.neg_nonneg
  pos_ordered := x.pos_ordered
  neg_ordered := x.neg_ordered
  gamma1 := x.sum - c
  delta := x.sumSq
  pos_sq_summable := x.pos_sq_summable
  neg_sq_summable := x.neg_sq_summable
  square_sum_le := by rw [x.pos_sq_tsum, x.neg_sq_tsum, x.sumSq_split]

@[simp] theorem toParameters_gamma2 {N : ℕ} (x : Tuple N) (c : ℝ) :
    (x.toParameters c).gamma2 = 0 := by
  simp only [Parameters.gamma2, toParameters]
  rw [x.pos_sq_tsum, x.neg_sq_tsum, ← x.sumSq_split]
  ring

theorem E_toParameters {N : ℕ} (x : Tuple N) (c : ℝ) :
    E (x.toParameters c) = renormalizedPolynomial x c := by
  ext z
  rw [E_eq_quadraticProduct, renormalizedPolynomial, x.polynomial_eq_quadraticProduct]
  simp only [toParameters]
  rw [Complex.ofReal_sub]
  have he : -((x.sum : ℂ) - c) * z - (x.sumSq : ℂ) / 2 * z ^ 2 =
      (c : ℂ) * z + (-(x.sum : ℂ) * z - (x.sumSq : ℂ) / 2 * z ^ 2) := by ring
  rw [he, Complex.exp_add]
  ring

end Tuple

theorem renormalizedPolynomial_entire {N : ℕ} (x : Tuple N) (c : ℝ) :
    Differentiable ℂ (renormalizedPolynomial x c) := by
  rw [← x.E_toParameters c]
  exact E_entire _

theorem renormalizedPolynomial_jet {N : ℕ} (x : Tuple N) (c : ℝ) :
    Jet (renormalizedPolynomial x c) 1 (-((x.sum - c : ℝ) : ℂ))
      (((x.sum - c : ℝ) : ℂ) ^ 2 - (x.sumSq : ℂ)) := by
  rw [← x.E_toParameters c]
  exact E_jet (x.toParameters c)

end OV
