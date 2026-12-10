module

public import HeatFlow.HeatBasic
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial

namespace HeatFlow

/-- Iterated holomorphic differentiation of an affine substitution. -/
theorem iterate_derivative_comp_affine (p : Polynomial ℂ) (a b : ℂ) (k : ℕ) :
    (derivative^[k]) (p.comp (C a * X + C b)) =
      C (a ^ k) * ((derivative^[k]) p).comp (C a * X + C b) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_mul]
    simp only [derivative_C, zero_mul, zero_add, derivative_comp, derivative_add,
      derivative_mul, derivative_X, derivative_C, zero_mul, zero_add, mul_one, add_zero]
    rw [Function.iterate_succ_apply']
    simp [pow_succ, mul_assoc]

/-- Holomorphic affine covariance. The forward form also permits zero scale. -/
theorem heat_comp_affine (N : Size) (t : ℂ) (p : Polynomial ℂ) (a b : ℂ) :
    heat N t (p.comp (C a * X + C b)) =
      (heat N (t * a ^ 2) p).comp (C a * X + C b) := by
  let A : Polynomial ℂ := C a * X + C b
  let m := (p.comp A).natDegree + p.natDegree + 1
  rw [heat_eq_sum_range N t (p.comp A) m (by dsimp [m]; omega),
    heat_eq_sum_range N (t * a ^ 2) p m (by dsimp [m]; omega), sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  rw [iterate_derivative_comp_affine, mul_comp, C_comp]
  rw [← mul_assoc, ← C_mul]
  congr 2
  simp only [div_pow, mul_pow, ← pow_mul]
  ring

/-- The inverse-square convention used for nonzero affine scales in Eq. (51). -/
theorem heat_comp_affine_inv (N : Size) (t : ℂ) (p : Polynomial ℂ) (a b : ℂ)
    (ha : a ≠ 0) :
    (heat N t p).comp (C a * X + C b) =
      heat N (t / a ^ 2) (p.comp (C a * X + C b)) := by
  rw [heat_comp_affine, div_mul_cancel₀ _ (pow_ne_zero 2 ha)]

/-- Heat commutes with translation. -/
theorem heat_comp_translation (N : Size) (t : ℂ) (p : Polynomial ℂ) (b : ℂ) :
    heat N t (p.comp (X + C b)) = (heat N t p).comp (X + C b) := by
  simpa using heat_comp_affine N t p 1 b

end HeatFlow
