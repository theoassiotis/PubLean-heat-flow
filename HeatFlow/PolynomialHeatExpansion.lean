module

public import HeatFlow.PolynomialHermite

/-! Finite expansion in the heat-Hermite basis, with coefficients obtained by inverse heat. -/

@[expose] public section
noncomputable section
open Polynomial

namespace HeatFlow

theorem heat_finset_sum {ι : Type*} (N : Size) (t : ℂ) (s : Finset ι)
    (p : ι → Polynomial ℂ) :
    heat N t (∑ i ∈ s, p i) = ∑ i ∈ s, heat N t (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, heat_add, ih]

/-- Every polynomial has a finite heat-Hermite expansion at any adequate cutoff. -/
theorem polynomial_eq_sum_heatHermite (N : Size) (c : ℂ) (p : Polynomial ℂ)
    (m : ℕ) (hm : p.natDegree + 1 ≤ m) :
    p = ∑ k ∈ Finset.range m, C ((heat N c p).coeff k) * heatHermite N c k := by
  have hr := Polynomial.as_sum_range_C_mul_X_pow' (heat N c p)
    (show (heat N c p).natDegree < m by rw [natDegree_heat]; omega)
  have he := congrArg (heat N (-c)) hr
  rw [heat_neg_heat, heat_finset_sum] at he
  simpa only [heat_C_mul, heatHermite] using he

theorem eval_eq_sum_heatHermite (N : Size) (c : ℂ) (p : Polynomial ℂ)
    (m : ℕ) (hm : p.natDegree + 1 ≤ m) (z : ℂ) :
    p.eval z = ∑ k ∈ Finset.range m,
      (heat N c p).coeff k * (heatHermite N c k).eval z := by
  have he := congrArg (fun r : Polynomial ℂ => r.eval z)
    (polynomial_eq_sum_heatHermite N c p m hm)
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] using he

/-- Expansion with the original polynomial's natural finite cutoff. -/
theorem polynomial_eq_sum_heatHermite_natDegree (N : Size) (c : ℂ) (p : Polynomial ℂ) :
    p = ∑ k ∈ Finset.range (p.natDegree + 1),
      C ((heat N c p).coeff k) * heatHermite N c k :=
  polynomial_eq_sum_heatHermite N c p _ le_rfl

/-- Covariance heat transports the basis while keeping every expansion coefficient. -/
theorem heat_eq_sum_heatHermite (N : Size) (c₀ c₁ : ℂ) (p : Polynomial ℂ)
    (m : ℕ) (hm : p.natDegree + 1 ≤ m) :
    heat N (c₀ - c₁) p = ∑ k ∈ Finset.range m,
      C ((heat N c₀ p).coeff k) * heatHermite N c₁ k := by
  have he := congrArg (heat N (c₀ - c₁)) (polynomial_eq_sum_heatHermite N c₀ p m hm)
  rw [heat_finset_sum] at he
  simpa only [heat_C_mul, heat_heatHermite] using he

end HeatFlow
