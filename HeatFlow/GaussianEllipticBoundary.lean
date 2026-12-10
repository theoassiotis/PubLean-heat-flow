module

public import HeatFlow.GaussianPolynomialNormTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite Gaussian polynomial identities at closed covariance admissibility.
The constructed laws may be degenerate; no planar density is asserted here.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Polynomial
open OV.MatrixModel

namespace HeatFlow

theorem ellipticScalar_discriminant_nonneg (σ : ℝ) (κ : ℂ) (h : ‖κ‖ ≤ σ) :
    0 ≤ σ ^ 2 - ‖κ‖ ^ 2 := by
  have := norm_nonneg κ
  nlinarith

theorem ellipticScalarA_sq_of_norm_le (σ : ℝ) (κ : ℂ) (h : ‖κ‖ ≤ σ) :
    ellipticScalarA σ κ ^ 2 = (σ + Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2)) / 2 := by
  apply Real.sq_sqrt
  have := (norm_nonneg κ).trans h
  have := Real.sqrt_nonneg (σ ^ 2 - ‖κ‖ ^ 2)
  linarith

theorem ellipticScalarA_pos_of_pos_of_norm_le (σ : ℝ) (κ : ℂ)
    (hσ : 0 < σ) (_h : ‖κ‖ ≤ σ) : 0 < ellipticScalarA σ κ := by
  apply Real.sqrt_pos.mpr
  have := Real.sqrt_nonneg (σ ^ 2 - ‖κ‖ ^ 2)
  linarith

private theorem norm_le_zero_covariance (κ : ℂ) (h : ‖κ‖ ≤ (0 : ℝ)) : κ = 0 :=
  norm_eq_zero.mp (le_antisymm h (norm_nonneg κ))

/-- The pseudocovariance certificate includes singular and zero-variance laws. -/
theorem ellipticScalar_pseudocovariance_of_norm_le (σ : ℝ) (κ : ℂ) (h : ‖κ‖ ≤ σ) :
    2 * (ellipticScalarA σ κ : ℂ) * ellipticScalarB σ κ = κ := by
  by_cases hσ : σ = 0
  · subst σ
    have hκ := norm_le_zero_covariance κ h
    subst κ
    simp [ellipticScalarA, ellipticScalarB]
  · have hσpos : 0 < σ := lt_of_le_of_ne ((norm_nonneg κ).trans h) (Ne.symm hσ)
    have ha : (ellipticScalarA σ κ : ℂ) ≠ 0 := by
      exact_mod_cast (ellipticScalarA_pos_of_pos_of_norm_le σ κ hσpos h).ne'
    rw [ellipticScalarB]
    field_simp

theorem ellipticScalarB_normSq_of_norm_le (σ : ℝ) (κ : ℂ) (h : ‖κ‖ ≤ σ) :
    Complex.normSq (ellipticScalarB σ κ) =
      (σ - Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2)) / 2 := by
  by_cases hσ : σ = 0
  · subst σ
    have hκ := norm_le_zero_covariance κ h
    subst κ
    simp [ellipticScalarA, ellipticScalarB]
  · have hσpos : 0 < σ := lt_of_le_of_ne ((norm_nonneg κ).trans h) (Ne.symm hσ)
    have ha := ellipticScalarA_pos_of_pos_of_norm_le σ κ hσpos h
    have hd := Real.sq_sqrt (ellipticScalar_discriminant_nonneg σ κ h)
    have hden : Complex.normSq (2 * (ellipticScalarA σ κ : ℂ)) =
        4 * ellipticScalarA σ κ ^ 2 := by
      rw [Complex.normSq_mul, Complex.normSq_ofReal]
      norm_num
      ring
    rw [ellipticScalarB, Complex.normSq_div, hden, Complex.normSq_eq_norm_sq]
    apply (div_eq_iff (by positivity : 4 * ellipticScalarA σ κ ^ 2 ≠ 0)).mpr
    rw [ellipticScalarA_sq_of_norm_le σ κ h]
    nlinarith

/-- The total-variance certificate remains valid on the closed admissible cone. -/
theorem ellipticScalar_variance_of_norm_le (σ : ℝ) (κ : ℂ) (h : ‖κ‖ ≤ σ) :
    Complex.normSq (ellipticScalarA σ κ : ℂ) +
      Complex.normSq (ellipticScalarB σ κ) = σ := by
  rw [Complex.normSq_ofReal, ← pow_two, ellipticScalarA_sq_of_norm_le σ κ h,
    ellipticScalarB_normSq_of_norm_le σ κ h]
  ring

theorem ellipticScalar_determinant_of_norm_le (σ : ℝ) (κ : ℂ) (h : ‖κ‖ ≤ σ) :
    ellipticScalarA σ κ ^ 2 - Complex.normSq (ellipticScalarB σ κ) =
      Real.sqrt (σ ^ 2 - ‖κ‖ ^ 2) := by
  rw [ellipticScalarA_sq_of_norm_le σ κ h, ellipticScalarB_normSq_of_norm_le σ κ h]
  ring

/-- The zero-variance canonical construction is exactly a point mass. -/
@[simp] theorem ellipticScalarGaussian_zero : ellipticScalarGaussian 0 0 = Measure.dirac 0 := by
  have hmap : (ellipticScalarCLM 0 0 : ℂ → ℂ) = fun _ => 0 := by
    funext z
    simp [ellipticScalarCLM_apply, ellipticScalarA, ellipticScalarB]
  rw [ellipticScalarGaussian, hmap, Measure.map_const, measure_univ, one_smul]

/-- Closed admissibility survives division by the positive matrix size. -/
theorem ellipticScalar_admissible_div_size_closed (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ ≤ v) :
    ‖c / (N : ℕ)‖ ≤ v / (N : ℕ) := by
  rw [norm_div, RCLike.norm_natCast]
  exact div_le_div_of_nonneg_right h (by exact_mod_cast N.pos.le)

/-- The actual constructed law satisfies Stein's identity at every admissible covariance. -/
theorem ellipticScalarGaussian_polynomial_stein_closed (σ : ℝ) (κ : ℂ) (h : ‖κ‖ ≤ σ) :
    HasPolynomialSteinIdentity (ellipticScalarGaussian σ κ) κ (σ : ℂ) := by
  intro p q
  have hp := integral_standardComplexGaussian_map_linear_stein
    (ellipticScalarA σ κ : ℂ) (ellipticScalarB σ κ) p q
  rw [ellipticScalar_pseudocovariance_of_norm_le σ κ h,
    ellipticScalar_variance_of_norm_le σ κ h] at hp
  exact hp

/-- Canonical Gaussian heat-Hermite orthogonality, including singular covariance laws. -/
theorem integral_ellipticScalarGaussian_heatHermite_closed (N : Size) (v : ℝ) (c : ℂ)
    (h : ‖c‖ ≤ v) (k l : ℕ) :
    (∫ z : ℂ, (heatHermite N c k).eval z * star ((heatHermite N c l).eval z)
      ∂ellipticScalarGaussian (v / (N : ℕ)) (c / (N : ℕ))) =
      if k = l then (k.factorial : ℂ) * ((v : ℂ) / (N : ℕ)) ^ k else 0 := by
  have hd := ellipticScalar_admissible_div_size_closed N v c h
  have hp := integral_heatHermite_mul_star_of_stein
    (ellipticScalarGaussian (v / (N : ℕ)) (c / (N : ℕ))) N c
    (Complex.ofReal (v / (N : ℕ)))
    (integrable_ellipticScalarGaussian_polynomial_mul_star _ _)
    (ellipticScalarGaussian_polynomial_stein_closed _ _ hd) k l
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using hp

/-- The finite polynomial Parseval identity does not require a nondegenerate planar density. -/
theorem integral_ellipticScalarGaussian_polynomial_norm_sq_closed (N : Size) (v : ℝ) (c : ℂ)
    (h : ‖c‖ ≤ v) (p : Polynomial ℂ) :
    (∫ z : ℂ, ‖p.eval z‖ ^ 2 ∂ellipticScalarGaussian (v / (N : ℕ)) (c / (N : ℕ))) =
      ∑ n ∈ Finset.range (p.natDegree + 1),
        ‖(heat N c p).coeff n‖ ^ 2 * (n.factorial : ℝ) * (v / (N : ℕ)) ^ n := by
  apply integral_polynomial_norm_sq_of_heatHermite_orthogonal
    (ellipticScalarGaussian (v / (N : ℕ)) (c / (N : ℕ))) N c (v / (N : ℕ))
  · exact integrable_ellipticScalarGaussian_polynomial_mul_star _ _
  · intro k l
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using
      integral_ellipticScalarGaussian_heatHermite_closed N v c h k l

/-- Canonical finite norm transfer on the closed covariance domain, including `v = 0`. -/
theorem integral_ellipticScalarGaussian_heat_norm_sq_closed (N : Size) (v : ℝ)
    (c₀ c₁ : ℂ) (h₀ : ‖c₀‖ ≤ v) (h₁ : ‖c₁‖ ≤ v) (p : Polynomial ℂ) :
    (∫ z : ℂ, ‖(heat N (c₀ - c₁) p).eval z‖ ^ 2
      ∂ellipticScalarGaussian (v / (N : ℕ)) (c₁ / (N : ℕ))) =
      ∫ z : ℂ, ‖p.eval z‖ ^ 2
        ∂ellipticScalarGaussian (v / (N : ℕ)) (c₀ / (N : ℕ)) := by
  rw [integral_ellipticScalarGaussian_polynomial_norm_sq_closed N v c₁ h₁,
    integral_ellipticScalarGaussian_polynomial_norm_sq_closed N v c₀ h₀,
    natDegree_heat, heat_heat]
  have ht : c₁ + (c₀ - c₁) = c₀ := by ring
  rw [ht]

/-- A common arbitrary mean also permits the degenerate endpoint laws. -/
theorem integral_ellipticScalarGaussian_translate_heat_norm_sq_closed (N : Size) (v : ℝ)
    (c₀ c₁ a : ℂ) (h₀ : ‖c₀‖ ≤ v) (h₁ : ‖c₁‖ ≤ v) (p : Polynomial ℂ) :
    (∫ z : ℂ, ‖(heat N (c₀ - c₁) p).eval z‖ ^ 2
      ∂(ellipticScalarGaussian (v / (N : ℕ)) (c₁ / (N : ℕ))).map (fun z : ℂ => a + z)) =
      ∫ z : ℂ, ‖p.eval z‖ ^ 2
        ∂(ellipticScalarGaussian (v / (N : ℕ)) (c₀ / (N : ℕ))).map (fun z : ℂ => a + z) := by
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  have h := integral_ellipticScalarGaussian_heat_norm_sq_closed N v c₀ c₁ h₀ h₁
    (p.comp (X + C a))
  simp only [heat_comp_translation, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C] at h
  simpa only [add_comm] using h

theorem integral_ellipticScalarGaussian_translate_covarianceHeat_norm_sq_closed (N : Size) (v : ℝ)
    (c₀ c₁ a : ℂ) (h₀ : ‖c₀‖ ≤ v) (h₁ : ‖c₁‖ ≤ v) (p : Polynomial ℂ) :
    (∫ z : ℂ, ‖(covarianceHeat N c₀ c₁ p).eval z‖ ^ 2
      ∂(ellipticScalarGaussian (v / (N : ℕ)) (c₁ / (N : ℕ))).map (fun z : ℂ => a + z)) =
      ∫ z : ℂ, ‖p.eval z‖ ^ 2
        ∂(ellipticScalarGaussian (v / (N : ℕ)) (c₀ / (N : ℕ))).map (fun z : ℂ => a + z) :=
  integral_ellipticScalarGaussian_translate_heat_norm_sq_closed N v c₀ c₁ a h₀ h₁ p

@[simp] theorem ellipticScalarGaussian_zero_translate (a : ℂ) :
    (ellipticScalarGaussian 0 0).map (fun z : ℂ => a + z) = Measure.dirac a := by simp

end HeatFlow
