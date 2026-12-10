module

public import HeatFlow.GaussianProductPolynomialMoments
public import HeatFlow.GaussianEllipticBoundary
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Polynomial

namespace HeatFlow

/-- Finite tensor products of the variance-normalized heat-Hermite polynomials. -/
def tensorHeatHermite {ι : Type*} [Fintype ι] (κ : ι → ℂ) (k : ι → ℕ) (z : ι → ℂ) : ℂ :=
  ∏ i, (heatHermite 1 (κ i) (k i)).eval (z i)

theorem integrable_tensorHeatHermite_mul_star {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (k l : ι → ℕ) :
    Integrable (fun z => tensorHeatHermite κ k z * star (tensorHeatHermite κ l z))
      (ellipticProductGaussian σ κ) := by
  classical
  have hf (i : ι) := integrable_ellipticScalarGaussian_polynomial_mul_star (σ i) (κ i)
    (heatHermite 1 (κ i) (k i)) (heatHermite 1 (κ i) (l i))
  simpa only [tensorHeatHermite, ellipticProductGaussian, star_prod, Finset.prod_mul_distrib] using
    Integrable.fintype_prod_dep hf

/-- Tensor orthogonality includes singular covariances and zero variance. -/
theorem integral_tensorHeatHermite_mul_star {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (h : ∀ i, ‖κ i‖ ≤ σ i) (k l : ι → ℕ) :
    (∫ z, tensorHeatHermite κ k z * star (tensorHeatHermite κ l z)
      ∂ellipticProductGaussian σ κ) =
      if k = l then ∏ i, (Nat.factorial (k i) : ℂ) * (σ i : ℂ) ^ (k i) else 0 := by
  classical
  simp only [tensorHeatHermite, ellipticProductGaussian, star_prod, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod
    (fun i (z : ℂ) => (heatHermite 1 (κ i) (k i)).eval z *
      star ((heatHermite 1 (κ i) (l i)).eval z))
    (μ := fun i => ellipticScalarGaussian (σ i) (κ i))]
  have hi (i : ι) :
      (∫ z : ℂ, (heatHermite 1 (κ i) (k i)).eval z * star ((heatHermite 1 (κ i) (l i)).eval z)
        ∂ellipticScalarGaussian (σ i) (κ i)) =
        if k i = l i then (Nat.factorial (k i) : ℂ) * (σ i : ℂ) ^ (k i) else 0 := by
    simpa using integral_ellipticScalarGaussian_heatHermite_closed 1 (σ i) (κ i) (h i) (k i) (l i)
  simp_rw [hi]
  by_cases he : k = l
  · subst l
    simp
  · simp only [he, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := not_forall.mp (fun hh => he (funext hh))
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [hi, ite_false]

private theorem tensor_sum_mul_star {ι : Type*} [Fintype ι]
    (κ : ι → ℂ) (S : Finset (ι → ℕ)) (a b : (ι → ℕ) → ℂ) (z : ι → ℂ) :
    (∑ k ∈ S, a k * tensorHeatHermite κ k z) * star (∑ l ∈ S, b l * tensorHeatHermite κ l z) =
      ∑ k ∈ S, ∑ l ∈ S, (a k * star (b l)) *
        (tensorHeatHermite κ k z * star (tensorHeatHermite κ l z)) := by
  rw [star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [star_mul]
  ring

/-- Finite mixed Parseval, with all tensor moments supplied by the actual product law. -/
theorem integral_tensorHeatHermite_sum_mul_star {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (h : ∀ i, ‖κ i‖ ≤ σ i)
    (S : Finset (ι → ℕ)) (a b : (ι → ℕ) → ℂ) :
    (∫ z, (∑ k ∈ S, a k * tensorHeatHermite κ k z) *
      star (∑ l ∈ S, b l * tensorHeatHermite κ l z) ∂ellipticProductGaussian σ κ) =
      ∑ k ∈ S, a k * star (b k) *
        ∏ i, (Nat.factorial (k i) : ℂ) * (σ i : ℂ) ^ (k i) := by
  classical
  simp_rw [tensor_sum_mul_star]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, integral_tensorHeatHermite_mul_star σ κ h]
      simp [mul_ite, hk, mul_assoc]
    · intro l _
      exact (integrable_tensorHeatHermite_mul_star σ κ k l).const_mul _
  · intro k _
    apply integrable_finsetSum
    intro l _
    exact (integrable_tensorHeatHermite_mul_star σ κ k l).const_mul _

private theorem complex_norm_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℂ) :
    Complex.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂μ) = ∫ ω, f ω * star (f ω) ∂μ := by
  rw [← integral_complex_ofReal (f := fun ω => ‖f ω‖ ^ 2) (μ := μ)]
  apply integral_congr_ae
  filter_upwards [] with ω
  have he : f ω * star (f ω) = (Complex.normSq (f ω) : ℂ) := Complex.mul_conj (f ω)
  rw [Complex.normSq_eq_norm_sq] at he
  exact he.symm

/-- Covariance change preserves every finite tensor-Hermite expansion norm. -/
theorem integral_tensorHeatHermite_sum_norm_transfer {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (κ₀ κ₁ : ι → ℂ)
    (h₀ : ∀ i, ‖κ₀ i‖ ≤ σ i) (h₁ : ∀ i, ‖κ₁ i‖ ≤ σ i)
    (S : Finset (ι → ℕ)) (a : (ι → ℕ) → ℂ) :
    (∫ z, ‖∑ k ∈ S, a k * tensorHeatHermite κ₁ k z‖ ^ 2 ∂ellipticProductGaussian σ κ₁) =
      ∫ z, ‖∑ k ∈ S, a k * tensorHeatHermite κ₀ k z‖ ^ 2 ∂ellipticProductGaussian σ κ₀ := by
  apply Complex.ofReal_injective
  rw [complex_norm_integral, complex_norm_integral,
    integral_tensorHeatHermite_sum_mul_star σ κ₁ h₁,
    integral_tensorHeatHermite_sum_mul_star σ κ₀ h₀]

end HeatFlow
