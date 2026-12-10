module

public import HeatFlow.HeatHermiteMehler
public import HeatFlow.GaussianPolynomialNormTransfer

/-! Finite heat-Hermite kernel control and the actual elliptic Gaussian
polynomial point-evaluation estimate in Eq. (37). -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators

namespace HeatFlow

/-- Polynomial squared norms are genuinely integrable under the actual scalar law. -/
theorem integrable_planarPolynomial_norm_sq (N : Size) (c : ℂ) (p : Polynomial ℂ) :
    Integrable (fun w : ℂ => ‖p.eval w‖ ^ 2)
      (ellipticScalarGaussian (1 / (N : ℕ)) (c / (N : ℕ))) := by
  simpa only [norm_mul, norm_star, ← pow_two] using
    (integrable_ellipticScalarGaussian_polynomial_mul_star
      (1 / (N : ℕ)) (c / (N : ℕ)) p p).norm

/-- Exact finite-cutoff Parseval in the standard size-normalized elliptic law. -/
theorem integral_planarPolynomial_norm_sq_cutoff (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (p : Polynomial ℂ) (m : ℕ) (hm : p.natDegree + 1 ≤ m) :
    (∫ w : ℂ, ‖p.eval w‖ ^ 2
      ∂ellipticScalarGaussian (1 / (N : ℕ)) (c / (N : ℕ))) =
      ∑ k ∈ Finset.range m, ‖(heat N c p).coeff k‖ ^ 2 * ellipticHermiteNormSq N k := by
  rw [integral_ellipticScalarGaussian_polynomial_norm_sq N 1 c hc p]
  have hs : (∑ k ∈ Finset.range (p.natDegree + 1),
      ‖(heat N c p).coeff k‖ ^ 2 * ellipticHermiteNormSq N k) =
      ∑ k ∈ Finset.range m, ‖(heat N c p).coeff k‖ ^ 2 * ellipticHermiteNormSq N k := by
    apply Finset.sum_subset (Finset.range_mono hm)
    intro k hk hnot
    have hdeg : (heat N c p).natDegree < k := by
      rw [natDegree_heat]
      simp only [Finset.mem_range] at hk hnot
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    simp
  rw [← hs]
  apply Finset.sum_congr rfl
  intro k hk
  unfold ellipticHermiteNormSq
  rw [div_pow, one_pow]
  ring

/-- Weighted finite Cauchy--Schwarz gives the exact finite heat-Hermite kernel bound. -/
theorem norm_sq_polynomial_eval_le_heatHermite_kernel (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (p : Polynomial ℂ) (m : ℕ) (hm : p.natDegree + 1 ≤ m) (z : ℂ) :
    ‖p.eval z‖ ^ 2 ≤
      (∫ w : ℂ, ‖p.eval w‖ ^ 2
        ∂ellipticScalarGaussian (1 / (N : ℕ)) (c / (N : ℕ))) *
      ∑ k ∈ Finset.range m, ‖(heatHermite N c k).eval z‖ ^ 2 / ellipticHermiteNormSq N k := by
  have hnorm : ‖p.eval z‖ ≤ ∑ k ∈ Finset.range m,
      ‖(heat N c p).coeff k‖ * ‖(heatHermite N c k).eval z‖ := by
    rw [eval_eq_sum_heatHermite N c p m hm z]
    simpa only [norm_mul] using
      (norm_sum_le (Finset.range m) (fun k => (heat N c p).coeff k * (heatHermite N c k).eval z))
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range m)
    (r := fun k => ‖(heat N c p).coeff k‖ * ‖(heatHermite N c k).eval z‖)
    (f := fun k => ‖(heat N c p).coeff k‖ ^ 2 * ellipticHermiteNormSq N k)
    (g := fun k => ‖(heatHermite N c k).eval z‖ ^ 2 / ellipticHermiteNormSq N k)
    (fun k _ => mul_nonneg (sq_nonneg _) (ellipticHermiteNormSq_pos N k).le)
    (fun k _ => div_nonneg (sq_nonneg _) (ellipticHermiteNormSq_pos N k).le)
    (fun k _ => by
      have hw := (ellipticHermiteNormSq_pos N k).ne'
      apply le_of_eq
      field_simp)
  rw [← integral_planarPolynomial_norm_sq_cutoff N c hc p m hm] at hcs
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun k _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hnorm).trans hcs

/-- Eq. (37), in fact valid for every finite-degree polynomial. -/
theorem norm_sq_polynomial_eval_le_planarGaussian (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (p : Polynomial ℂ) (z : ℂ) :
    ‖p.eval z‖ ^ 2 ≤
      (∫ w : ℂ, ‖p.eval w‖ ^ 2
        ∂ellipticScalarGaussian (1 / (N : ℕ)) (c / (N : ℕ))) *
        ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ *
          Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c 0 z)) := by
  exact (norm_sq_polynomial_eval_le_heatHermite_kernel N c hc p (p.natDegree + 1) le_rfl z).trans
    (mul_le_mul_of_nonneg_left
      (sum_heatHermite_diagonal_le_mehler N c hc z (p.natDegree + 1))
      (integral_nonneg fun w => sq_nonneg _))

/-- The paper's degree-at-most-N version, with its degree hypothesis explicit. -/
theorem norm_sq_polynomial_eval_le_planarGaussian_of_natDegree_le (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) (p : Polynomial ℂ) (hp : p.natDegree ≤ (N : ℕ)) (z : ℂ) :
    ‖p.eval z‖ ^ 2 ≤
      (∫ w : ℂ, ‖p.eval w‖ ^ 2
        ∂ellipticScalarGaussian (1 / (N : ℕ)) (c / (N : ℕ))) *
        ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ *
          Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c 0 z)) := by
  exact (norm_sq_polynomial_eval_le_heatHermite_kernel N c hc p ((N : ℕ) + 1)
    (Nat.add_le_add_right hp 1) z).trans
    (mul_le_mul_of_nonneg_left
      (sum_heatHermite_diagonal_le_mehler N c hc z ((N : ℕ) + 1))
      (integral_nonneg fun w => sq_nonneg _))

end HeatFlow
