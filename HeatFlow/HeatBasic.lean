module

public import HeatFlow.Definitions
import Mathlib.Tactic.Ring

/-! Algebraic properties of the finite heat series, arXiv:2608.05185v2, Eq. (2).
The cutoffs below are justified by nilpotence of polynomial differentiation. -/

@[expose] public section
noncomputable section
open Polynomial

namespace HeatFlow

/-- Terms above the natural heat cutoff vanish. -/
theorem heat_term_eq_zero (N : Size) (t : ℂ) (p : Polynomial ℂ) (k : ℕ)
    (hk : p.natDegree / 2 + 1 ≤ k) :
    Polynomial.C ((t / (2 * (N : ℕ) : ℂ)) ^ k / (Nat.factorial k : ℂ)) *
      (Polynomial.derivative^[2 * k]) p = 0 := by
  rw [Polynomial.iterate_derivative_eq_zero (by omega : p.natDegree < 2 * k), mul_zero]

/-- The heat sum may be taken over any larger finite range. -/
theorem heat_eq_sum_range (N : Size) (t : ℂ) (p : Polynomial ℂ) (m : ℕ)
    (hm : p.natDegree / 2 + 1 ≤ m) :
    heat N t p = ∑ k ∈ Finset.range m,
      Polynomial.C ((t / (2 * (N : ℕ) : ℂ)) ^ k / (Nat.factorial k : ℂ)) *
        (Polynomial.derivative^[2 * k]) p := by
  unfold heat
  apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
  intro k _ hk
  exact heat_term_eq_zero N t p k (by simpa only [Finset.mem_range, not_lt] using hk)

@[simp] theorem heat_zero (N : Size) (t : ℂ) : heat N t 0 = 0 := by
  simp [heat]

@[simp] theorem heat_zero_time (N : Size) (p : Polynomial ℂ) : heat N 0 p = p := by
  unfold heat
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp

/-- Coefficients at or above the original degree are unchanged. -/
theorem coeff_heat_of_natDegree_le (N : Size) (t : ℂ) (p : Polynomial ℂ)
    (n : ℕ) (hn : p.natDegree ≤ n) : (heat N t p).coeff n = p.coeff n := by
  unfold heat
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2 * k)]
    simp
  · simp

/-- Heat cannot increase the polynomial's natural degree. -/
theorem natDegree_heat_le (N : Size) (t : ℂ) (p : Polynomial ℂ) :
    (heat N t p).natDegree ≤ p.natDegree := by
  apply Polynomial.natDegree_le_of_degree_le
  apply (Polynomial.degree_le_iff_coeff_zero _ _).mpr
  intro n hn
  have hn' : p.natDegree < n := by exact_mod_cast hn
  rw [coeff_heat_of_natDegree_le N t p n hn'.le]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hn'

@[simp] theorem natDegree_heat (N : Size) (t : ℂ) (p : Polynomial ℂ) :
    (heat N t p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_heat_le N t p)
  rw [coeff_heat_of_natDegree_le N t p p.natDegree le_rfl]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp

@[simp] theorem leadingCoeff_heat (N : Size) (t : ℂ) (p : Polynomial ℂ) :
    (heat N t p).leadingCoeff = p.leadingCoeff := by
  change (heat N t p).coeff (heat N t p).natDegree = p.coeff p.natDegree
  rw [natDegree_heat, coeff_heat_of_natDegree_le N t p _ le_rfl]

@[simp] theorem heat_eq_zero_iff (N : Size) (t : ℂ) (p : Polynomial ℂ) :
    heat N t p = 0 ↔ p = 0 := by
  rw [← Polynomial.leadingCoeff_eq_zero, leadingCoeff_heat, Polynomial.leadingCoeff_eq_zero]

@[simp] theorem degree_heat (N : Size) (t : ℂ) (p : Polynomial ℂ) :
    (heat N t p).degree = p.degree := by
  by_cases hp : p = 0
  · simp [hp]
  have hheat : heat N t p ≠ 0 := fun h => hp ((heat_eq_zero_iff N t p).mp h)
  rw [Polynomial.degree_eq_natDegree hheat, Polynomial.degree_eq_natDegree hp, natDegree_heat]

@[simp] theorem monic_heat_iff (N : Size) (t : ℂ) (p : Polynomial ℂ) :
    (heat N t p).Monic ↔ p.Monic := by
  simp only [Polynomial.Monic, leadingCoeff_heat]

theorem monic_heat (N : Size) (t : ℂ) {p : Polynomial ℂ} (hp : p.Monic) :
    (heat N t p).Monic :=
  (monic_heat_iff N t p).mpr hp

theorem heat_add (N : Size) (t : ℂ) (p q : Polynomial ℂ) :
    heat N t (p + q) = heat N t p + heat N t q := by
  let m := (p + q).natDegree + p.natDegree + q.natDegree + 1
  rw [heat_eq_sum_range N t (p + q) m (by dsimp [m]; omega),
    heat_eq_sum_range N t p m (by dsimp [m]; omega),
    heat_eq_sum_range N t q m (by dsimp [m]; omega), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [iterate_map_add Polynomial.derivative, mul_add]

theorem heat_C_mul (N : Size) (t c : ℂ) (p : Polynomial ℂ) :
    heat N t (Polynomial.C c * p) = Polynomial.C c * heat N t p := by
  let m := (Polynomial.C c * p).natDegree + p.natDegree + 1
  rw [heat_eq_sum_range N t (Polynomial.C c * p) m (by dsimp [m]; omega),
    heat_eq_sum_range N t p m (by dsimp [m]; omega), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.iterate_derivative_C_mul]
  ring

theorem heat_smul (N : Size) (t c : ℂ) (p : Polynomial ℂ) :
    heat N t (c • p) = c • heat N t p := by
  simpa only [Polynomial.smul_eq_C_mul] using heat_C_mul N t c p

/-- Formal differentiation commutes with the polynomial heat operator. -/
theorem derivative_heat (N : Size) (t : ℂ) (p : Polynomial ℂ) :
    (heat N t p).derivative = heat N t p.derivative := by
  let m := p.natDegree + 1
  rw [heat_eq_sum_range N t p m (by dsimp [m]; omega),
    heat_eq_sum_range N t p.derivative m (by
      have hd := Polynomial.natDegree_derivative_le p
      dsimp [m]
      omega), Polynomial.derivative_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.derivative_C_mul]
  congr 1
  exact (Function.iterate_succ_apply' Polynomial.derivative (2 * k) p).symm.trans
    (Function.iterate_succ_apply Polynomial.derivative (2 * k) p)

end HeatFlow
