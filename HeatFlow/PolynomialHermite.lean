module

public import HeatFlow.HeatSemigroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial

namespace HeatFlow

private theorem heat_coefficient_succ (N : Size) (t : ℂ) (k : ℕ) :
    ((t / (2 * (N : ℕ) : ℂ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ)) *
      (2 * (k + 1) : ℂ) =
      (t / (N : ℕ)) * ((t / (2 * (N : ℕ) : ℂ)) ^ k / (Nat.factorial k : ℂ)) := by
  have hN : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.ne_zero
  have hk : (Nat.factorial k : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  push_cast
  field_simp [hN, hk, hk1]

/-- Multiplication by X has the expected heat commutator. -/
theorem heat_mul_X (N : Size) (t : ℂ) (p : Polynomial ℂ) :
    heat N t (p * X) = heat N t p * X + C (t / (N : ℕ)) * heat N t p.derivative := by
  let m := p.natDegree + 1
  have hd : (p * X).natDegree ≤ p.natDegree + 1 := by
    simpa only [natDegree_X] using (natDegree_mul_le (p := p) (q := (X : Polynomial ℂ)))
  have hd' := natDegree_derivative_le p
  rw [heat_eq_sum_range N t (p * X) (m + 1) (by dsimp [m]; omega),
    heat_eq_sum_range N t p (m + 1) (by dsimp [m]; omega),
    heat_eq_sum_range N t p.derivative m (by dsimp [m]; omega)]
  simp_rw [iterate_derivative_mul_X, mul_add]
  rw [Finset.sum_add_distrib]
  have hmain : (∑ k ∈ Finset.range (m + 1),
      C ((t / (2 * (N : ℕ) : ℂ)) ^ k / (Nat.factorial k : ℂ)) *
        ((derivative^[2 * k]) p * X)) =
      (∑ k ∈ Finset.range (m + 1),
        C ((t / (2 * (N : ℕ) : ℂ)) ^ k / (Nat.factorial k : ℂ)) *
          (derivative^[2 * k]) p) * X := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hmain]
  congr 1
  rw [Finset.sum_range_succ']
  simp only [zero_nsmul, mul_zero, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hi : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hi, Function.iterate_succ_apply]
  rw [nsmul_eq_mul, ← C_eq_natCast]
  rw [← mul_assoc, ← C_mul]
  have hcast : ((2 * (k + 1) : ℕ) : ℂ) = (2 * (k + 1) : ℂ) := by norm_cast
  rw [hcast, heat_coefficient_succ]
  rw [C_mul, mul_assoc]

/-- The polynomial heat-Hermite basis of Eq. (18). -/
def heatHermite (N : Size) (c : ℂ) (k : ℕ) : Polynomial ℂ := heat N (-c) (X ^ k)

@[simp] theorem heatHermite_zero (N : Size) (c : ℂ) : heatHermite N c 0 = 1 := by
  simp [heatHermite, heat]

@[simp] theorem heatHermite_natDegree (N : Size) (c : ℂ) (k : ℕ) :
    (heatHermite N c k).natDegree = k := by simp [heatHermite]

theorem heatHermite_monic (N : Size) (c : ℂ) (k : ℕ) : (heatHermite N c k).Monic :=
  monic_heat N (-c) (monic_X_pow k)

/-- Appell differentiation, in a successor form avoiding subtraction endpoints. -/
theorem heatHermite_derivative_succ (N : Size) (c : ℂ) (k : ℕ) :
    (heatHermite N c (k + 1)).derivative = C (k + 1 : ℂ) * heatHermite N c k := by
  unfold heatHermite
  rw [derivative_heat, derivative_X_pow, heat_C_mul]
  simp

@[simp] theorem heatHermite_one (N : Size) (c : ℂ) : heatHermite N c 1 = X := by
  simp [heatHermite, heat]

/-- A uniform recurrence in derivative form, including degree zero. -/
theorem heatHermite_succ (N : Size) (c : ℂ) (k : ℕ) :
    heatHermite N c (k + 1) = X * heatHermite N c k -
      C (c / (N : ℕ)) * (heatHermite N c k).derivative := by
  unfold heatHermite
  rw [pow_succ, heat_mul_X, derivative_heat]
  have hc : -c / (N : ℕ) = -(c / (N : ℕ)) := by ring
  rw [hc, C_neg]
  ring

/-- Three-term recurrence with the exact source pseudocovariance c/N. -/
theorem heatHermite_recurrence (N : Size) (c : ℂ) (k : ℕ) :
    heatHermite N c (k + 2) =
      X * heatHermite N c (k + 1) - C ((k + 1 : ℂ) * c / (N : ℕ)) * heatHermite N c k := by
  unfold heatHermite
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, heat_mul_X,
    derivative_X_pow, heat_C_mul]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, ← C_mul]
  have hc : (-c / (N : ℕ)) * (k + 1 : ℂ) = -((k + 1 : ℂ) * c / (N : ℕ)) := by ring
  rw [hc, C_neg]
  ring

/-- Changing covariance transports the heat-Hermite basis exactly. -/
theorem heat_heatHermite (N : Size) (c₀ c₁ : ℂ) (k : ℕ) :
    heat N (c₀ - c₁) (heatHermite N c₀ k) = heatHermite N c₁ k := by
  unfold heatHermite
  rw [heat_heat]
  congr 1
  ring

end HeatFlow
