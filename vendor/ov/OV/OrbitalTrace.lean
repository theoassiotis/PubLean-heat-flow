module

public import OV.DixonAnderson

/-!
# The diagonal increment of one orbital link

The algebraic identity in Assiotis–Najnudel Proposition 5.1. This identifies the
last diagonal increment, not the bottom entry of a general orbital array.
-/

@[expose] public section

open Finset Polynomial MeasureTheory ProbabilityTheory

namespace OV.Tuple

theorem continuous_sum (N : ℕ) : Continuous (@Tuple.sum N) :=
  continuous_finsetSum _ (fun i _ => continuous_entry i)

theorem measurable_sum (N : ℕ) : Measurable (@Tuple.sum N) :=
  (continuous_sum N).measurable

end OV.Tuple

namespace OV.Orbital

theorem rootPolynomial_nextCoeff {N : ℕ} (x : Tuple N) :
    (rootPolynomial x).nextCoeff = -x.sum := by
  simpa only [rootPolynomial, Tuple.sum] using
    (prod_X_sub_C_nextCoeff (s := Finset.univ) x.x)

theorem deletePolynomial_pred_coeff {N : ℕ} (hN : 0 < N)
    (y : Tuple (N + 1)) (j : Fin (N + 1)) :
    (deletePolynomial y j).coeff (N - 1) = -∑ k ∈ Finset.univ.erase j, y.x k := by
  have h := nextCoeff_of_natDegree_pos (p := deletePolynomial y j)
    (by rw [deletePolynomial_natDegree]; exact hN)
  rw [deletePolynomial_natDegree] at h
  rw [← h, deletePolynomial, prod_X_sub_C_nextCoeff]

/-- Sum of the top row minus sum of the sampled lower row is its weighted mean.
This holds deterministically for all simplex weights and repeated top entries. -/
theorem interlacingRoots_trace_difference {N : ℕ} (y : Tuple (N + 1)) (d : Weights N) :
    y.sum - (interlacingRoots y d).sum = ∑ j, d.val j * y.x j := by
  classical
  cases N with
  | zero =>
    have hd : d.val 0 = 1 := by simpa using d.property.2
    simp [Tuple.sum, hd]
  | succ N =>
    have hr : (rootPolynomial (interlacingRoots y d)).coeff (N + 1 - 1) =
        -(interlacingRoots y d).sum := by
      have h := nextCoeff_of_natDegree_pos (p := rootPolynomial (interlacingRoots y d))
        (by rw [rootPolynomial_natDegree]; omega)
      rw [rootPolynomial_natDegree, rootPolynomial_nextCoeff] at h
      exact h.symm
    have he := congrArg (fun p : ℝ[X] => p.coeff (N + 1 - 1)) (interlacingRoots_spec y d).2
    simp only [weightedDeletePolynomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, deletePolynomial_pred_coeff (by omega : 0 < N + 1), hr] at he
    have hsum : ∀ j : Fin (N + 1 + 1),
        (∑ k ∈ Finset.univ.erase j, y.x k) = y.sum - y.x j := by
      intro j
      exact Finset.sum_erase_eq_sub (Finset.mem_univ j)
    simp_rw [hsum, neg_sub, mul_sub] at he
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, d.property.2, one_mul] at he
    linarith

/-- The last diagonal increment of a link has the symmetric Dirichlet-mean law.
No exchangeability of all the diagonal increments is asserted here. -/
theorem dixonAndersonKernel_trace_difference (N : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) :
    (dixonAndersonKernel N θ hθ y).map (fun x => y.sum - x.sum) =
      (symmetricDirichlet N θ).map (fun d => ∑ j, d.val j * y.x j) := by
  have hm : Measurable (interlacingRoots y) :=
    (measurable_interlacingRoots N).comp measurable_prodMk_left
  have hd : Measurable (fun x : Tuple N => y.sum - x.sum) :=
    measurable_const.sub (Tuple.measurable_sum N)
  rw [dixonAndersonKernel_apply, Measure.map_map hd hm]
  congr 1
  funext d
  exact interlacingRoots_trace_difference y d

/-- Gamma(theta,1) representation of the same increment, with the normalization
fallback eliminated using its proved nullity. -/
theorem dixonAndersonKernel_trace_difference_gamma (N : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) :
    (dixonAndersonKernel N θ hθ y).map (fun x => y.sum - x.sum) =
      (gammaVector N θ).map (fun u => (∑ j, u j * y.x j) / ∑ j, u j) := by
  have hm : Measurable (fun d : Weights N => ∑ j, d.val j * y.x j) :=
    (continuous_finsetSum _ (fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).mul continuous_const)).measurable
  rw [dixonAndersonKernel_trace_difference, symmetricDirichlet,
    Measure.map_map hm (measurable_normalizeGammaVector N)]
  apply Measure.map_congr
  filter_upwards [gammaVector_ae_pos N hθ] with u hu
  simp only [Function.comp_apply, normalizeGammaVector_of_pos hu, div_mul_eq_mul_div,
    Finset.sum_div]

end OV.Orbital
