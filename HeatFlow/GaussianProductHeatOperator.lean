module

public import HeatFlow.GaussianProductHeat
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RingTheory.Nilpotent.Exp

@[expose] public section
noncomputable section
open MvPolynomial

namespace HeatFlow

variable {ι η : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- Partial differentiation cannot increase the degree in any coordinate. -/
theorem degreeOf_pderiv_le (p : MvPolynomial ι ℂ) (i j : ι) :
    (pderiv i p).degreeOf j ≤ p.degreeOf j := by
  apply degreeOf_le_iff.mpr
  intro d hd
  have hc : (pderiv i p).coeff d ≠ 0 := mem_support_iff.mp hd
  rw [coeff_pderiv] at hc
  have hp : p.coeff (d + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hc
  have hb := monomial_le_degreeOf j (mem_support_iff.mpr hp)
  exact (by simp only [Finsupp.add_apply] at hb; omega : d j ≤ p.degreeOf j)

omit [DecidableEq ι] in
/-- Iterated partial derivatives commute with an equivalence of variable types. -/
theorem rename_iterate_pderiv (e : ι ≃ η) (i : ι) (k : ℕ) (p : MvPolynomial ι ℂ) :
    rename e ((pderiv i)^[k] p) = (pderiv (e i))^[k] (rename e p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← pderiv_rename e.injective, ih,
      Function.iterate_succ_apply']

/-- Every coordinate derivative is locally nilpotent, with its exact degree bound. -/
theorem iterate_pderiv_eq_zero_of_degreeOf_lt (p : MvPolynomial ι ℂ) (i : ι) (k : ℕ)
    (hk : p.degreeOf i < k) : (pderiv i)^[k] p = 0 := by
  let e := Equiv.optionSubtypeNe i
  apply (renameEquiv ℂ e.symm).injective
  change rename e.symm ((pderiv i)^[k] p) = rename e.symm 0
  rw [rename_iterate_pderiv, map_zero]
  have he : e.symm i = none := Equiv.optionSubtypeNe_symm_self i
  rw [he]
  apply (optionEquivLeft ℂ {j // j ≠ i}).injective
  rw [optionEquivLeft_iterate_pderiv_none, map_zero]
  apply Polynomial.iterate_derivative_eq_zero
  rw [natDegree_optionEquivLeft]
  have hd := degreeOf_rename_of_injective (p := p) e.symm.injective i
  rw [he] at hd
  omega

/-- A fixed coordinate-degree box, preserved by every partial derivative. -/
def coordinateDegreesLE (d : ℕ) : Submodule ℂ (MvPolynomial ι ℂ) where
  carrier := {p | ∀ i, p.degreeOf i ≤ d}
  zero_mem' := by intro i; simp
  add_mem' hp hq := by
    intro i
    exact (degreeOf_add_le i _ _).trans (max_le (hp i) (hq i))
  smul_mem' c p hp := by
    intro i
    rw [MvPolynomial.smul_eq_C_mul]
    exact (degreeOf_C_mul_le p i c).trans (hp i)

/-- Partial differentiation restricted to a fixed coordinate-degree box. -/
def boundedCoordinateDerivative (d : ℕ) (i : ι) :
    Module.End ℂ (coordinateDegreesLE (ι := ι) d) :=
  (pderiv i).toLinearMap.restrict fun p hp j => (degreeOf_pderiv_le p i j).trans (hp j)

omit [DecidableEq ι] in
@[simp]
theorem coe_boundedCoordinateDerivative (d : ℕ) (i : ι) (p : coordinateDegreesLE (ι := ι) d) :
    (boundedCoordinateDerivative d i p : MvPolynomial ι ℂ) = pderiv i p := rfl

omit [DecidableEq ι] in
@[simp]
theorem coe_boundedCoordinateDerivative_pow (d : ℕ) (i : ι) (k : ℕ)
    (p : coordinateDegreesLE (ι := ι) d) :
    ((boundedCoordinateDerivative d i ^ k) p : MvPolynomial ι ℂ) = (pderiv i)^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_boundedCoordinateDerivative, ih,
      Function.iterate_succ_apply']

/-- Coordinate derivatives are genuinely nilpotent on every fixed degree box. -/
theorem boundedCoordinateDerivative_pow_eq_zero (d : ℕ) (i : ι) :
    boundedCoordinateDerivative d i ^ (d + 1) = 0 := by
  ext p : 1
  apply Subtype.ext
  rw [coe_boundedCoordinateDerivative_pow]
  exact iterate_pderiv_eq_zero_of_degreeOf_lt p i (d + 1) (Nat.lt_succ_of_le (p.property i))

omit [DecidableEq ι] in
/-- Bounded coordinate derivatives commute. -/
theorem boundedCoordinateDerivative_commute (d : ℕ) (i j : ι) :
    Commute (boundedCoordinateDerivative d i) (boundedCoordinateDerivative d j) := by
  ext p : 1
  apply Subtype.ext
  change pderiv i (pderiv j (p : MvPolynomial ι ℂ)) = pderiv j (pderiv i (p : MvPolynomial ι ℂ))
  exact pderiv_comm i j (p : MvPolynomial ι ℂ)

/-- Exact coordinate partial-derivative series for the relabeled scalar heat. -/
theorem coordinateHeatAt_eq_sum_pderiv (i : ι) (t : ℂ) (p : MvPolynomial ι ℂ) :
    coordinateHeatAt i t p =
      ∑ k ∈ Finset.range (p.degreeOf i / 2 + 1),
        ((t / 2) ^ k / (k.factorial : ℂ)) • (pderiv i)^[2 * k] p := by
  let e := Equiv.optionSubtypeNe i
  have hd : (rename e.symm p).degreeOf none = p.degreeOf i := by
    simpa [e] using degreeOf_rename_of_injective (p := p) e.symm.injective i
  rw [coordinateHeatAt, coordinateHeat_eq_sum_pderiv, hd, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_mul, rename_C, rename_iterate_pderiv]
  simp [MvPolynomial.rename_rename, MvPolynomial.C_mul']

/-- Larger finite ranges give the same coordinate heat polynomial. -/
theorem coordinateHeatAt_eq_sum_range (i : ι) (t : ℂ) (p : MvPolynomial ι ℂ)
    (m : ℕ) (hm : p.degreeOf i / 2 + 1 ≤ m) :
    coordinateHeatAt i t p =
      ∑ k ∈ Finset.range m, ((t / 2) ^ k / (k.factorial : ℂ)) • (pderiv i)^[2 * k] p := by
  rw [coordinateHeatAt_eq_sum_pderiv]
  apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
  intro k hk hnot
  have hk' : p.degreeOf i / 2 + 1 ≤ k := by simpa only [Finset.mem_range, not_lt] using hnot
  rw [iterate_pderiv_eq_zero_of_degreeOf_lt p i (2 * k) (by omega), smul_zero]

/-- The bounded generator for scalar covariance heat in one coordinate. -/
def boundedCoordinateGenerator (d : ℕ) (i : ι) (t : ℂ) :
    Module.End ℂ (coordinateDegreesLE (ι := ι) d) := (t / 2) • boundedCoordinateDerivative d i ^ 2

omit [DecidableEq ι] in
@[simp]
theorem coe_boundedCoordinateGenerator_pow (d : ℕ) (i : ι) (t : ℂ) (k : ℕ)
    (p : coordinateDegreesLE (ι := ι) d) :
    ((boundedCoordinateGenerator d i t ^ k) p : MvPolynomial ι ℂ) =
      (t / 2) ^ k • (pderiv i)^[2 * k] p := by
  rw [boundedCoordinateGenerator, smul_pow, LinearMap.smul_apply, Submodule.coe_smul,
    ← pow_mul, coe_boundedCoordinateDerivative_pow]

theorem boundedCoordinateGenerator_pow_eq_zero (d : ℕ) (i : ι) (t : ℂ) :
    boundedCoordinateGenerator d i t ^ (d + 1) = 0 := by
  rw [boundedCoordinateGenerator, smul_pow, ← pow_mul,
    pow_eq_zero_of_le (by omega : d + 1 ≤ 2 * (d + 1))
      (boundedCoordinateDerivative_pow_eq_zero d i), smul_zero]

/-- Each actual coordinate heat equals the finite nilpotent exponential on a degree box. -/
theorem coordinateHeatAt_eq_bounded_exp (d : ℕ) (i : ι) (t : ℂ)
    (p : coordinateDegreesLE (ι := ι) d) :
    coordinateHeatAt i t (p : MvPolynomial ι ℂ) =
      (IsNilpotent.exp (boundedCoordinateGenerator d i t) p : MvPolynomial ι ℂ) := by
  rw [coordinateHeatAt_eq_sum_range i t p (d + 1)
      (by have hp := p.property i; omega),
    IsNilpotent.exp_eq_sum (boundedCoordinateGenerator_pow_eq_zero d i t)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  change _ = (coordinateDegreesLE d).subtype
    (∑ k ∈ Finset.range (d + 1), (k.factorial : ℚ)⁻¹ •
      ((boundedCoordinateGenerator d i t ^ k) p))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change _ = (k.factorial : ℚ)⁻¹ •
    (((boundedCoordinateGenerator d i t ^ k) p) : MvPolynomial ι ℂ)
  rw [coe_boundedCoordinateGenerator_pow, ← Rat.cast_smul_eq_qsmul ℂ, smul_smul]
  congr 1
  simp only [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
  ring

omit [DecidableEq ι] in
/-- Coordinate heat generators commute, including different heat parameters. -/
theorem boundedCoordinateGenerator_commute (d : ℕ) (i j : ι) (t u : ℂ) :
    Commute (boundedCoordinateGenerator d i t) (boundedCoordinateGenerator d j u) := by
  exact (((boundedCoordinateDerivative_commute d i j).pow_pow 2 2).smul_left (t / 2)).smul_right (u / 2)

/-- The sum of the generators in a coordinate list. -/
def boundedProductCoordinateGenerator (d : ℕ) (difference : ι → ℂ) (coordinates : List ι) :
    Module.End ℂ (coordinateDegreesLE (ι := ι) d) :=
  (coordinates.map fun i => boundedCoordinateGenerator d i (difference i)).sum

omit [DecidableEq ι] in
/-- A coordinate generator commutes with every finite sum of coordinate generators. -/
theorem boundedCoordinateGenerator_commute_sum (d : ℕ) (i : ι) (t : ℂ)
    (difference : ι → ℂ) (coordinates : List ι) :
    Commute (boundedCoordinateGenerator d i t)
      (boundedProductCoordinateGenerator d difference coordinates) := by
  apply Commute.list_sum_right
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact boundedCoordinateGenerator_commute d i j t (difference j)

/-- Every finite sum of the commuting coordinate generators is nilpotent. -/
theorem boundedProductCoordinateGenerator_isNilpotent (d : ℕ) (difference : ι → ℂ)
    (coordinates : List ι) : IsNilpotent (boundedProductCoordinateGenerator d difference coordinates) := by
  induction coordinates with
  | nil => simp [boundedProductCoordinateGenerator]
  | cons i is ih =>
    change IsNilpotent (boundedCoordinateGenerator d i (difference i) +
      boundedProductCoordinateGenerator d difference is)
    exact (boundedCoordinateGenerator_commute_sum d i (difference i) difference is).isNilpotent_add
      ⟨d + 1, boundedCoordinateGenerator_pow_eq_zero d i (difference i)⟩ ih

/-- Sequential coordinate heat is the single exponential of the sum generator. -/
theorem productCoordinateHeat_eq_bounded_exp (d : ℕ) (difference : ι → ℂ) (coordinates : List ι)
    (p : coordinateDegreesLE (ι := ι) d) :
    productCoordinateHeat difference coordinates (p : MvPolynomial ι ℂ) =
      (IsNilpotent.exp (boundedProductCoordinateGenerator d difference coordinates) p : MvPolynomial ι ℂ) := by
  induction coordinates generalizing p with
  | nil => simp [productCoordinateHeat, boundedProductCoordinateGenerator]
  | cons i is ih =>
    rw [productCoordinateHeat, ih, coordinateHeatAt_eq_bounded_exp]
    change _ = (IsNilpotent.exp (boundedCoordinateGenerator d i (difference i) +
      boundedProductCoordinateGenerator d difference is) p : MvPolynomial ι ℂ)
    rw [IsNilpotent.exp_add_of_commute
      (boundedCoordinateGenerator_commute_sum d i (difference i) difference is)
      ⟨d + 1, boundedCoordinateGenerator_pow_eq_zero d i (difference i)⟩
      (boundedProductCoordinateGenerator_isNilpotent d difference is)]
    rfl

/-- The same finite generator sum acting on the full multivariate polynomial ring. -/
def productCoordinateGenerator (difference : ι → ℂ) (coordinates : List ι) :
    Module.End ℂ (MvPolynomial ι ℂ) :=
  (coordinates.map fun i => (difference i / 2) • (pderiv i).toLinearMap ^ 2).sum

omit [DecidableEq ι] in
/-- Restriction to the degree box preserves the action of the generator sum. -/
theorem coe_boundedProductCoordinateGenerator (d : ℕ) (difference : ι → ℂ) (coordinates : List ι)
    (p : coordinateDegreesLE (ι := ι) d) :
    (boundedProductCoordinateGenerator d difference coordinates p : MvPolynomial ι ℂ) =
      productCoordinateGenerator difference coordinates (p : MvPolynomial ι ℂ) := by
  induction coordinates with
  | nil => rfl
  | cons i is ih =>
    change ((boundedCoordinateGenerator d i (difference i) p : coordinateDegreesLE d) : MvPolynomial ι ℂ) +
      (boundedProductCoordinateGenerator d difference is p : MvPolynomial ι ℂ) =
      ((difference i / 2) • (pderiv i).toLinearMap ^ 2) (p : MvPolynomial ι ℂ) +
        productCoordinateGenerator difference is (p : MvPolynomial ι ℂ)
    rw [ih]
    congr 1

omit [DecidableEq ι] in
theorem coe_boundedProductCoordinateGenerator_pow (d : ℕ) (difference : ι → ℂ)
    (coordinates : List ι) (k : ℕ) (p : coordinateDegreesLE (ι := ι) d) :
    ((boundedProductCoordinateGenerator d difference coordinates ^ k) p : MvPolynomial ι ℂ) =
      (productCoordinateGenerator difference coordinates ^ k) (p : MvPolynomial ι ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_boundedProductCoordinateGenerator, ih,
      pow_succ', mul_apply_eq_comp]

/-- Every sufficiently long generator truncation equals the sequential coordinate heat. -/
theorem productCoordinateHeat_eq_sum_generator (d : ℕ) (difference : ι → ℂ)
    (coordinates : List ι) (p : coordinateDegreesLE (ι := ι) d) (cutoff : ℕ)
    (hcutoff : boundedProductCoordinateGenerator d difference coordinates ^ cutoff = 0) :
    productCoordinateHeat difference coordinates (p : MvPolynomial ι ℂ) =
      ∑ k ∈ Finset.range cutoff, ((k.factorial : ℂ)⁻¹) •
        (productCoordinateGenerator difference coordinates ^ k) (p : MvPolynomial ι ℂ) := by
  rw [productCoordinateHeat_eq_bounded_exp, IsNilpotent.exp_eq_sum hcutoff]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  change (coordinateDegreesLE d).subtype
    (∑ k ∈ Finset.range cutoff, (k.factorial : ℚ)⁻¹ •
      ((boundedProductCoordinateGenerator d difference coordinates ^ k) p)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change (k.factorial : ℚ)⁻¹ •
    (((boundedProductCoordinateGenerator d difference coordinates ^ k) p) : MvPolynomial ι ℂ) = _
  rw [coe_boundedProductCoordinateGenerator_pow, ← Rat.cast_smul_eq_qsmul ℂ]
  simp

end HeatFlow
