module

public import HeatFlow.PolynomialHeatExpansion
public import HeatFlow.GaussianEllipticDensity
public import HeatFlow.HeatAffine
public import HeatFlow.GaussianHermiteOrthogonality

/-!
Finite Parseval and covariance norm transfer from an explicitly orthogonal
heat-Hermite basis. Concrete Gaussian instantiations use the proved scalar
orthogonality theorem; no orthogonality input is hidden in such instantiations.
-/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial

namespace HeatFlow

private theorem eval_mul_star_eval_eq_hermite_sum (N : Size) (c : ℂ)
    (p q : Polynomial ℂ) (m : ℕ)
    (hp : p.natDegree + 1 ≤ m) (hq : q.natDegree + 1 ≤ m) (z : ℂ) :
    p.eval z * star (q.eval z) =
      ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
        ((heat N c p).coeff k * star ((heat N c q).coeff l)) *
          ((heatHermite N c k).eval z * star ((heatHermite N c l).eval z)) := by
  rw [eval_eq_sum_heatHermite N c p m hp z, eval_eq_sum_heatHermite N c q m hq z,
    star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [star_mul]
  ring

/-- Conditional finite Parseval: its orthogonality and integrability inputs are explicit. -/
theorem integral_polynomial_mul_star_of_heatHermite_orthogonal (μ : Measure ℂ)
    (N : Size) (c : ℂ) (ρ : ℝ)
    (hI : ∀ p q : Polynomial ℂ, Integrable (fun z => p.eval z * star (q.eval z)) μ)
    (hO : ∀ k l : ℕ,
      (∫ z : ℂ, (heatHermite N c k).eval z * star ((heatHermite N c l).eval z) ∂μ) =
        if k = l then (k.factorial : ℂ) * (ρ : ℂ) ^ k else 0)
    (p q : Polynomial ℂ) (m : ℕ)
    (hp : p.natDegree + 1 ≤ m) (hq : q.natDegree + 1 ≤ m) :
    (∫ z : ℂ, p.eval z * star (q.eval z) ∂μ) =
      ∑ n ∈ Finset.range m, (heat N c p).coeff n * star ((heat N c q).coeff n) *
        (n.factorial : ℂ) * (ρ : ℂ) ^ n := by
  simp_rw [eval_mul_star_eval_eq_hermite_sum N c p q m hp hq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, hO]
      simp [mul_ite, hk, mul_assoc]
    · intro l _
      exact (hI (heatHermite N c k) (heatHermite N c l)).const_mul _
  · intro k _
    apply integrable_finsetSum
    intro l _
    exact (hI (heatHermite N c k) (heatHermite N c l)).const_mul _

private theorem mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Conditional heat-Hermite Parseval for the real squared polynomial norm. -/
theorem integral_polynomial_norm_sq_of_heatHermite_orthogonal (μ : Measure ℂ)
    (N : Size) (c : ℂ) (ρ : ℝ)
    (hI : ∀ p q : Polynomial ℂ, Integrable (fun z => p.eval z * star (q.eval z)) μ)
    (hO : ∀ k l : ℕ,
      (∫ z : ℂ, (heatHermite N c k).eval z * star ((heatHermite N c l).eval z) ∂μ) =
        if k = l then (k.factorial : ℂ) * (ρ : ℂ) ^ k else 0)
    (p : Polynomial ℂ) :
    (∫ z : ℂ, ‖p.eval z‖ ^ 2 ∂μ) =
      ∑ n ∈ Finset.range (p.natDegree + 1),
        ‖(heat N c p).coeff n‖ ^ 2 * (n.factorial : ℝ) * ρ ^ n := by
  have h := integral_polynomial_mul_star_of_heatHermite_orthogonal μ N c ρ hI hO
    p p (p.natDegree + 1) le_rfl le_rfl
  simp_rw [mul_star_eq_norm_sq] at h
  rw [integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  rw [h]
  push_cast
  rfl

/-- A finite algebraic norm-transfer criterion with all analytic inputs explicit. -/
theorem integral_heat_norm_sq_eq_of_orthogonal (μ₀ μ₁ : Measure ℂ)
    (N : Size) (c₀ c₁ : ℂ) (ρ : ℝ)
    (hI₀ : ∀ p q : Polynomial ℂ, Integrable (fun z => p.eval z * star (q.eval z)) μ₀)
    (hI₁ : ∀ p q : Polynomial ℂ, Integrable (fun z => p.eval z * star (q.eval z)) μ₁)
    (hO₀ : ∀ k l : ℕ,
      (∫ z : ℂ, (heatHermite N c₀ k).eval z * star ((heatHermite N c₀ l).eval z) ∂μ₀) =
        if k = l then (k.factorial : ℂ) * (ρ : ℂ) ^ k else 0)
    (hO₁ : ∀ k l : ℕ,
      (∫ z : ℂ, (heatHermite N c₁ k).eval z * star ((heatHermite N c₁ l).eval z) ∂μ₁) =
        if k = l then (k.factorial : ℂ) * (ρ : ℂ) ^ k else 0)
    (p : Polynomial ℂ) :
    (∫ z : ℂ, ‖(heat N (c₀ - c₁) p).eval z‖ ^ 2 ∂μ₁) =
      ∫ z : ℂ, ‖p.eval z‖ ^ 2 ∂μ₀ := by
  rw [integral_polynomial_norm_sq_of_heatHermite_orthogonal μ₁ N c₁ ρ hI₁ hO₁,
    integral_polynomial_norm_sq_of_heatHermite_orthogonal μ₀ N c₀ ρ hI₀ hO₀,
    natDegree_heat, heat_heat]
  have ht : c₁ + (c₀ - c₁) = c₀ := by ring
  rw [ht]

/-- Unconditional elliptic Gaussian Parseval, using the proved heat-Hermite orthogonality. -/
theorem integral_ellipticScalarGaussian_polynomial_norm_sq (N : Size) (v : ℝ) (c : ℂ)
    (h : ‖c‖ < v) (p : Polynomial ℂ) :
    (∫ z : ℂ, ‖p.eval z‖ ^ 2 ∂ellipticScalarGaussian (v / (N : ℕ)) (c / (N : ℕ))) =
      ∑ n ∈ Finset.range (p.natDegree + 1),
        ‖(heat N c p).coeff n‖ ^ 2 * (n.factorial : ℝ) * (v / (N : ℕ)) ^ n := by
  apply integral_polynomial_norm_sq_of_heatHermite_orthogonal
    (ellipticScalarGaussian (v / (N : ℕ)) (c / (N : ℕ))) N c (v / (N : ℕ))
  · exact integrable_ellipticScalarGaussian_polynomial_mul_star _ _
  · intro k l
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using
      integral_ellipticScalarGaussian_heatHermite N v c h k l

/-- Proposition 2.1 for the actual centered elliptic Gaussian laws. -/
theorem integral_ellipticScalarGaussian_heat_norm_sq (N : Size) (v : ℝ)
    (c₀ c₁ : ℂ) (h₀ : ‖c₀‖ < v) (h₁ : ‖c₁‖ < v) (p : Polynomial ℂ) :
    (∫ z : ℂ, ‖(heat N (c₀ - c₁) p).eval z‖ ^ 2
      ∂ellipticScalarGaussian (v / (N : ℕ)) (c₁ / (N : ℕ))) =
      ∫ z : ℂ, ‖p.eval z‖ ^ 2
        ∂ellipticScalarGaussian (v / (N : ℕ)) (c₀ / (N : ℕ)) := by
  rw [integral_ellipticScalarGaussian_polynomial_norm_sq N v c₁ h₁,
    integral_ellipticScalarGaussian_polynomial_norm_sq N v c₀ h₀,
    natDegree_heat, heat_heat]
  have ht : c₁ + (c₀ - c₁) = c₀ := by ring
  rw [ht]

/-- A common arbitrary mean is permitted, with heat acting on the original polynomial. -/
theorem integral_ellipticScalarGaussian_translate_heat_norm_sq (N : Size) (v : ℝ)
    (c₀ c₁ a : ℂ) (h₀ : ‖c₀‖ < v) (h₁ : ‖c₁‖ < v) (p : Polynomial ℂ) :
    (∫ z : ℂ, ‖(heat N (c₀ - c₁) p).eval z‖ ^ 2
      ∂(ellipticScalarGaussian (v / (N : ℕ)) (c₁ / (N : ℕ))).map (fun z : ℂ => a + z)) =
      ∫ z : ℂ, ‖p.eval z‖ ^ 2
        ∂(ellipticScalarGaussian (v / (N : ℕ)) (c₀ / (N : ℕ))).map (fun z : ℂ => a + z) := by
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  have h := integral_ellipticScalarGaussian_heat_norm_sq N v c₀ c₁ h₀ h₁
    (p.comp (X + C a))
  simp only [heat_comp_translation, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C] at h
  simpa only [add_comm] using h

/-- The literal density-normalized norm-transfer identity of Proposition 2.1, Eq. (19). -/
theorem integral_elliptic_density_covarianceHeat_norm_sq (N : Size) (v : ℝ)
    (c₀ c₁ a : ℂ) (h₀ : ‖c₀‖ < v) (h₁ : ‖c₁‖ < v) (p : Polynomial ℂ) :
    (∫ z : ℂ, ‖(covarianceHeat N c₀ c₁ p).eval z‖ ^ 2
      ∂volume.withDensity (fun z : ℂ => ENNReal.ofReal
        (((N : ℕ) : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c₁‖ ^ 2)) *
          Real.exp (-((N : ℕ) : ℝ) *
            (v * ‖z - a‖ ^ 2 - (star c₁ * (z - a) ^ 2).re) / (v ^ 2 - ‖c₁‖ ^ 2))))) =
    ∫ z : ℂ, ‖p.eval z‖ ^ 2
      ∂volume.withDensity (fun z : ℂ => ENNReal.ofReal
        (((N : ℕ) : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c₀‖ ^ 2)) *
          Real.exp (-((N : ℕ) : ℝ) *
            (v * ‖z - a‖ ^ 2 - (star c₀ * (z - a) ^ 2).re) / (v ^ 2 - ‖c₀‖ ^ 2)))) := by
  rw [← ellipticScalarGaussian_translate_density_variance N v c₁ a h₁,
    ← ellipticScalarGaussian_translate_density_variance N v c₀ a h₀]
  exact integral_ellipticScalarGaussian_translate_heat_norm_sq N v c₀ c₁ a h₀ h₁ p

end HeatFlow
