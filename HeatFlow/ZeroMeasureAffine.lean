module

public import HeatFlow.ZeroMeasure
public import HeatFlow.MatrixAffine

/-!
Affine pushforwards of the zero and eigenvalue empirical measures. All roots
are retained as multisets, including repeated roots. This supplies the
measure-level affine normalization used with Eqs. (30) and (51).
-/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial
open scoped ENNReal

namespace HeatFlow

/-- Multiplication by a nonzero constant does not change the zero measure. -/
theorem zeroMeasure_C_mul (N : Size) (p : Polynomial ℂ) (c : ℂ) (hc : c ≠ 0) :
    zeroMeasure N (C c * p) = zeroMeasure N p := by
  simp only [zeroMeasure, Polynomial.roots_C_mul p hc]

theorem zeroMeasure_smul (N : Size) (p : Polynomial ℂ) (c : ℂ) (hc : c ≠ 0) :
    zeroMeasure N (c • p) = zeroMeasure N p := by
  simpa only [Polynomial.smul_eq_C_mul] using zeroMeasure_C_mul N p c hc

private theorem map_sum_dirac (s : Multiset ℂ) (f : ℂ → ℂ) (hf : Measurable f) :
    ((s.map (fun z => Measure.dirac z)).sum).map f =
      ((s.map f).map (fun z => Measure.dirac z)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [hf, ih]

/-- A nonzero affine composition identity induces the corresponding zero-measure
pushforward. No monicity or degree hypothesis is needed. -/
theorem zeroMeasure_eq_map_of_comp_affine (N : Size) (p q : Polynomial ℂ)
    (u b c : ℂ) (hu : u ≠ 0) (hc : c ≠ 0)
    (hcomp : q.comp (C u * X + C b) = C c * p) :
    zeroMeasure N q = (zeroMeasure N p).map (fun z => b + u * z) := by
  have hroots := Polynomial.map_roots_comp_C_mul_X_add_C q u b (isUnit_iff_ne_zero.mpr hu)
  rw [hcomp, Polynomial.roots_C_mul p hc] at hroots
  have hr : q.roots = p.roots.map (fun z => b + u * z) := by
    simpa only [add_comm] using hroots.symm
  have hf : Measurable (fun z : ℂ => b + u * z) :=
    measurable_const.add (measurable_const.mul measurable_id)
  simp only [zeroMeasure, hr, Measure.map_smul _ hf.aemeasurable, map_sum_dirac _ _ hf]

theorem eigenvalueMeasure_affine_of_ne_zero (N : Size) (A : Mat N) (u b : ℂ)
    (hu : u ≠ 0) :
    eigenvalueMeasure N (Matrix.scalar (Fin (N : ℕ)) b + u • A) =
      (eigenvalueMeasure N A).map (fun z => b + u * z) := by
  exact zeroMeasure_eq_map_of_comp_affine N A.charpoly
    (Matrix.scalar (Fin (N : ℕ)) b + u • A).charpoly u b (u ^ (N : ℕ))
    hu (pow_ne_zero _ hu) (charpoly_comp_affine N A u b)

private theorem sum_dirac_nsmul_singleton (n : ℕ) (b : ℂ) :
    ((n • ({b} : Multiset ℂ)).map (fun z => Measure.dirac z)).sum =
      (n : ℝ≥0∞) • Measure.dirac b := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.cast_add, add_smul]

/-- A scalar matrix has all `N` eigenvalues at the scalar, with multiplicity. -/
@[simp] theorem eigenvalueMeasure_scalar (N : Size) (b : ℂ) :
    eigenvalueMeasure N (Matrix.scalar (Fin (N : ℕ)) b) = Measure.dirac b := by
  have hpoly : (Matrix.scalar (Fin (N : ℕ)) b).charpoly =
      (X - C b) ^ (N : ℕ) := by
    change (Matrix.diagonal (fun _ : Fin (N : ℕ) => b)).charpoly = _
    rw [Matrix.charpoly_diagonal]
    simp
  simp only [eigenvalueMeasure, zeroMeasure, hpoly, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, sum_dirac_nsmul_singleton, smul_smul]
  rw [ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_smul]

/-- Eigenvalue empirical measures commute with every complex affine map,
including the constant map when `u = 0`. -/
theorem eigenvalueMeasure_affine (N : Size) (A : Mat N) (u b : ℂ) :
    eigenvalueMeasure N (Matrix.scalar (Fin (N : ℕ)) b + u • A) =
      (eigenvalueMeasure N A).map (fun z => b + u * z) := by
  by_cases hu : u = 0
  · subst u
    simp only [zero_smul, add_zero, zero_mul]
    rw [eigenvalueMeasure_scalar, Measure.map_const, eigenvalueMeasure_univ, one_smul]
  · exact eigenvalueMeasure_affine_of_ne_zero N A u b hu

/-- Heat zero measures transform with the inverse-square heat parameter. -/
theorem zeroMeasure_heat_charpoly_affine (N : Size) (A : Mat N)
    (t u b : ℂ) (hu : u ≠ 0) :
    zeroMeasure N (heat N t (Matrix.scalar (Fin (N : ℕ)) b + u • A).charpoly) =
      (zeroMeasure N (heat N (t / u ^ 2) A.charpoly)).map (fun z => b + u * z) := by
  exact zeroMeasure_eq_map_of_comp_affine N (heat N (t / u ^ 2) A.charpoly)
    (heat N t (Matrix.scalar (Fin (N : ℕ)) b + u • A).charpoly)
    u b (u ^ (N : ℕ)) hu (pow_ne_zero _ hu) (heat_charpoly_comp_affine N A t u b hu)

/-- Both covariance parameters divide by the complex square under normalization. -/
theorem zeroMeasure_covarianceHeat_charpoly_affine (N : Size) (A : Mat N)
    (c₀ c₁ u b : ℂ) (hu : u ≠ 0) :
    zeroMeasure N (covarianceHeat N c₀ c₁
      (Matrix.scalar (Fin (N : ℕ)) b + u • A).charpoly) =
      (zeroMeasure N (covarianceHeat N (c₀ / u ^ 2) (c₁ / u ^ 2) A.charpoly)).map
        (fun z => b + u * z) := by
  exact zeroMeasure_eq_map_of_comp_affine N
    (covarianceHeat N (c₀ / u ^ 2) (c₁ / u ^ 2) A.charpoly)
    (covarianceHeat N c₀ c₁ (Matrix.scalar (Fin (N : ℕ)) b + u • A).charpoly)
    u b (u ^ (N : ℕ)) hu (pow_ne_zero _ hu)
    (covarianceHeat_charpoly_comp_affine N A c₀ c₁ u b hu)

/-- The source-facing zero-measure identity used for the boundary normalization. -/
theorem zeroMeasure_covarianceHeat_charpoly_affine_source (N : Size) (A Z : Mat N)
    (c₀ c₁ u b : ℂ) (hu : u ≠ 0) :
    zeroMeasure N (covarianceHeat N c₀ c₁
      (Matrix.scalar (Fin (N : ℕ)) b + u • A + Z).charpoly) =
      (zeroMeasure N (covarianceHeat N (c₀ / u ^ 2) (c₁ / u ^ 2)
        (A + u⁻¹ • Z).charpoly)).map (fun z => b + u * z) := by
  exact zeroMeasure_eq_map_of_comp_affine N
    (covarianceHeat N (c₀ / u ^ 2) (c₁ / u ^ 2) (A + u⁻¹ • Z).charpoly)
    (covarianceHeat N c₀ c₁ (Matrix.scalar (Fin (N : ℕ)) b + u • A + Z).charpoly)
    u b (u ^ (N : ℕ)) hu (pow_ne_zero _ hu)
    (covarianceHeat_charpoly_affine_source N A Z c₀ c₁ u b hu)

end HeatFlow
