module

public import HeatFlow.HeatBasic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
The empirical zero and eigenvalue measures of arXiv:2608.05185v2, pp. 1–2.
The multiset of roots retains algebraic multiplicities. A polynomial of degree
`N` has normalized zero mass one; monicity is not needed for this fact.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace HeatFlow

private theorem sum_dirac_univ (s : Multiset ℂ) :
    (s.map (fun z => Measure.dirac z)).sum Set.univ = (s.card : ℝ≥0∞) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [ih, Nat.cast_add, add_comm]

/-- The mass is the number of roots, counted with multiplicity, divided by `N`.
This includes the zero polynomial, whose root multiset and natural degree are zero. -/
theorem zeroMeasure_univ (N : Size) (p : Polynomial ℂ) :
    zeroMeasure N p Set.univ = ((N : ℕ) : ℝ≥0∞)⁻¹ * (p.natDegree : ℝ≥0∞) := by
  simp only [zeroMeasure, smul_apply, smul_eq_mul, sum_dirac_univ,
    IsAlgClosed.card_roots_eq_natDegree]

/-- Degree `N` gives a probability measure, regardless of the leading coefficient. -/
theorem zeroMeasure_univ_of_natDegree (N : Size) (p : Polynomial ℂ)
    (hdeg : p.natDegree = (N : ℕ)) : zeroMeasure N p Set.univ = 1 := by
  rw [zeroMeasure_univ, hdeg]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

theorem isProbabilityMeasure_zeroMeasure (N : Size) (p : Polynomial ℂ)
    (hdeg : p.natDegree = (N : ℕ)) : IsProbabilityMeasure (zeroMeasure N p) :=
  ⟨zeroMeasure_univ_of_natDegree N p hdeg⟩

@[simp] theorem eigenvalueMeasure_univ (N : Size) (A : Mat N) :
    eigenvalueMeasure N A Set.univ = 1 := by
  apply zeroMeasure_univ_of_natDegree
  simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem isProbabilityMeasure_eigenvalueMeasure (N : Size) (A : Mat N) :
    IsProbabilityMeasure (eigenvalueMeasure N A) :=
  ⟨eigenvalueMeasure_univ N A⟩

/-- Polynomial heat preserves the total mass of the normalized zero measure. -/
@[simp] theorem zeroMeasure_heat_univ (N : Size) (t : ℂ) (p : Polynomial ℂ) :
    zeroMeasure N (heat N t p) Set.univ = zeroMeasure N p Set.univ := by
  rw [zeroMeasure_univ, zeroMeasure_univ, natDegree_heat]

theorem isProbabilityMeasure_zeroMeasure_heat (N : Size) (t : ℂ) (p : Polynomial ℂ)
    (hdeg : p.natDegree = (N : ℕ)) : IsProbabilityMeasure (zeroMeasure N (heat N t p)) :=
  isProbabilityMeasure_zeroMeasure N (heat N t p) (by simpa using hdeg)

@[simp] theorem zeroMeasure_heat_charpoly_univ (N : Size) (t : ℂ) (A : Mat N) :
    zeroMeasure N (heat N t A.charpoly) Set.univ = 1 := by
  rw [zeroMeasure_heat_univ]
  exact eigenvalueMeasure_univ N A

theorem isProbabilityMeasure_zeroMeasure_heat_charpoly (N : Size) (t : ℂ) (A : Mat N) :
    IsProbabilityMeasure (zeroMeasure N (heat N t A.charpoly)) :=
  ⟨zeroMeasure_heat_charpoly_univ N t A⟩

private theorem sum_dirac_singleton (s : Multiset ℂ) (z : ℂ) :
    (s.map (fun w => Measure.dirac w)).sum {z} = (s.count z : ℝ≥0∞) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    by_cases hw : w = z
    · simp [hw, ih, Nat.cast_add, add_comm]
    · simp [hw, Ne.symm hw, ih]

/-- At a point the empirical zero measure records its algebraic multiplicity. -/
theorem zeroMeasure_singleton (N : Size) (p : Polynomial ℂ) (z : ℂ) :
    zeroMeasure N p {z} =
      ((N : ℕ) : ℝ≥0∞)⁻¹ * (p.rootMultiplicity z : ℝ≥0∞) := by
  simp only [zeroMeasure, smul_apply, smul_eq_mul, sum_dirac_singleton,
    Polynomial.count_roots]

end HeatFlow
