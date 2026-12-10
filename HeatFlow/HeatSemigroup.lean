module

public import HeatFlow.HeatBasic
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Algebra.Rat

import Mathlib.Tactic.Ring

/-! The finite heat flow is the exponential of the nilpotent second derivative on each
bounded-degree polynomial space. This realizes the semigroup and inverse laws of Eq. (2). -/

@[expose] public section
noncomputable section

open Polynomial

namespace HeatFlow

/-- Differentiation restricted to a fixed degree bound. -/
def boundedDerivative (n : ℕ) : Module.End ℂ (Polynomial.degreeLE ℂ n) :=
  Polynomial.derivative.restrict fun _p hp => Polynomial.mem_degreeLE.mpr
    (Polynomial.degree_derivative_le.trans (Polynomial.mem_degreeLE.mp hp))

@[simp] theorem coe_boundedDerivative (n : ℕ) (p : Polynomial.degreeLE ℂ n) :
    (boundedDerivative n p : Polynomial ℂ) = Polynomial.derivative (p : Polynomial ℂ) := rfl

@[simp] theorem coe_boundedDerivative_pow (n k : ℕ) (p : Polynomial.degreeLE ℂ n) :
    ((boundedDerivative n ^ k) p : Polynomial ℂ) =
      (Polynomial.derivative^[k]) (p : Polynomial ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_boundedDerivative, ih,
      Function.iterate_succ_apply']

/-- On degree at most `n`, the `(n+1)`st derivative vanishes. -/
theorem boundedDerivative_pow_eq_zero (n : ℕ) : boundedDerivative n ^ (n + 1) = 0 := by
  ext p : 1
  apply Subtype.ext
  rw [coe_boundedDerivative_pow]
  have hp : (p : Polynomial ℂ).natDegree ≤ n :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.property)
  exact Polynomial.iterate_derivative_eq_zero (by omega)

/-- The generator appearing in the finite heat exponential. -/
def boundedHeatGenerator (n : ℕ) (a : ℂ) : Module.End ℂ (Polynomial.degreeLE ℂ n) :=
  a • boundedDerivative n ^ 2

@[simp] theorem coe_boundedHeatGenerator_pow (n k : ℕ) (a : ℂ)
    (p : Polynomial.degreeLE ℂ n) :
    ((boundedHeatGenerator n a ^ k) p : Polynomial ℂ) =
      a ^ k • (Polynomial.derivative^[2 * k]) (p : Polynomial ℂ) := by
  rw [boundedHeatGenerator, smul_pow, LinearMap.smul_apply, Submodule.coe_smul,
    ← pow_mul, coe_boundedDerivative_pow]

/-- The heat generator is nilpotent on every fixed degree bound. -/
theorem boundedHeatGenerator_pow_eq_zero (n : ℕ) (a : ℂ) :
    boundedHeatGenerator n a ^ (n + 1) = 0 := by
  rw [boundedHeatGenerator, smul_pow, ← pow_mul]
  rw [pow_eq_zero_of_le (by omega : n + 1 ≤ 2 * (n + 1))
    (boundedDerivative_pow_eq_zero n), smul_zero]

/-- Identify the finite heat sum with Mathlib's nilpotent exponential. -/
theorem heat_eq_bounded_exp (N : Size) (t : ℂ) (n : ℕ)
    (p : Polynomial.degreeLE ℂ n) :
    heat N t (p : Polynomial ℂ) =
      (IsNilpotent.exp (boundedHeatGenerator n (t / (2 * (N : ℕ) : ℂ))) p : Polynomial ℂ) := by
  have hp : (p : Polynomial ℂ).natDegree ≤ n :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.property)
  rw [heat_eq_sum_range N t (p : Polynomial ℂ) (n + 1) (by omega),
    IsNilpotent.exp_eq_sum (boundedHeatGenerator_pow_eq_zero n _)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  change _ = (Polynomial.degreeLE ℂ n).subtype
    (∑ k ∈ Finset.range (n + 1),
      (k.factorial : ℚ)⁻¹ • ((boundedHeatGenerator n (t / (2 * (N : ℕ) : ℂ)) ^ k) p))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ = (k.factorial : ℚ)⁻¹ •
    (((boundedHeatGenerator n (t / (2 * (N : ℕ) : ℂ))) ^ k) p : Polynomial ℂ)
  rw [coe_boundedHeatGenerator_pow, ← Rat.cast_smul_eq_qsmul ℂ, smul_smul]
  simp only [Rat.cast_inv, Rat.cast_natCast, Polynomial.smul_eq_C_mul,
    div_eq_mul_inv]
  congr 2
  ring

/-- Scalar multiples of the same second derivative commute. -/
theorem boundedHeatGenerator_commute (n : ℕ) (a b : ℂ) :
    Commute (boundedHeatGenerator n a) (boundedHeatGenerator n b) := by
  dsimp [boundedHeatGenerator, Commute, SemiconjBy]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a b]

/-- The signed polynomial heat flow has the additive semigroup law. -/
theorem heat_heat (N : Size) (t s : ℂ) (p : Polynomial ℂ) :
    heat N t (heat N s p) = heat N (t + s) p := by
  let n := p.natDegree
  let q : Polynomial.degreeLE ℂ n :=
    ⟨p, Polynomial.mem_degreeLE.mpr Polynomial.degree_le_natDegree⟩
  let a := t / (2 * (N : ℕ) : ℂ)
  let b := s / (2 * (N : ℕ) : ℂ)
  have hgen : boundedHeatGenerator n ((t + s) / (2 * (N : ℕ) : ℂ)) =
      boundedHeatGenerator n a + boundedHeatGenerator n b := by
    simp [boundedHeatGenerator, a, b, add_div, add_smul]
  have ha : IsNilpotent (boundedHeatGenerator n a) :=
    ⟨n + 1, boundedHeatGenerator_pow_eq_zero n a⟩
  have hb : IsNilpotent (boundedHeatGenerator n b) :=
    ⟨n + 1, boundedHeatGenerator_pow_eq_zero n b⟩
  have hexp := IsNilpotent.exp_add_of_commute
    (A := Module.End ℂ (Polynomial.degreeLE ℂ n))
    (boundedHeatGenerator_commute n a b) ha hb
  rw [heat_eq_bounded_exp N s n q,
    heat_eq_bounded_exp N t n (IsNilpotent.exp (boundedHeatGenerator n b) q),
    heat_eq_bounded_exp N (t + s) n q, hgen, hexp]
  rfl

/-- Reversing the signed heat parameter inverts the finite polynomial heat flow. -/
@[simp] theorem heat_neg_heat (N : Size) (t : ℂ) (p : Polynomial ℂ) :
    heat N (-t) (heat N t p) = p := by
  rw [heat_heat, neg_add_cancel, heat_zero_time]

@[simp] theorem heat_heat_neg (N : Size) (t : ℂ) (p : Polynomial ℂ) :
    heat N t (heat N (-t) p) = p := by
  rw [heat_heat, add_neg_cancel, heat_zero_time]

/-- Covariance transport has the sign `c₀ - c₁` and composes along endpoints. -/
theorem covarianceHeat_trans (N : Size) (c₀ c₁ c₂ : ℂ) (p : Polynomial ℂ) :
    covarianceHeat N c₁ c₂ (covarianceHeat N c₀ c₁ p) = covarianceHeat N c₀ c₂ p := by
  unfold covarianceHeat
  rw [heat_heat]
  congr 1
  ring

@[simp] theorem covarianceHeat_self (N : Size) (c : ℂ) (p : Polynomial ℂ) :
    covarianceHeat N c c p = p := by
  simp [covarianceHeat]

/-- Reversing covariance transport returns the original polynomial. -/
@[simp] theorem covarianceHeat_reverse (N : Size) (c₀ c₁ : ℂ) (p : Polynomial ℂ) :
    covarianceHeat N c₁ c₀ (covarianceHeat N c₀ c₁ p) = p := by
  rw [covarianceHeat_trans, covarianceHeat_self]

end HeatFlow
