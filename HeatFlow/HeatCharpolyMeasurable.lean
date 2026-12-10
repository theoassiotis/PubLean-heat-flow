module

public import HeatFlow.HeatCharpolyMoments

/-! Joint measurability of finite heat-characteristic-polynomial evaluations.
Only measurability of the random matrix is needed; the Gaussian law supplies
this condition in the source application. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial
open scoped ENNReal Topology

namespace HeatFlow

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Characteristic-polynomial coefficients are continuous functions of the
matrix entries, through their finite principal-minor formula. -/
theorem continuous_charpoly_coeff [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Continuous (fun M : Matrix ι ι ℂ => M.charpoly.coeff k) := by
  classical
  by_cases hk : k ≤ Fintype.card ι
  · have heq (M : Matrix ι ι ℂ) := Matrix.charpoly_coeff_eq_sum_minors M
      (Fintype.card ι - k) (Nat.sub_le _ _)
    have hsub : Fintype.card ι - (Fintype.card ι - k) = k := Nat.sub_sub_self hk
    simp only [hsub] at heq
    simp_rw [heq]
    fun_prop
  · have heq (M : Matrix ι ι ℂ) : M.charpoly.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Matrix.charpoly_natDegree_eq_dim]
        exact lt_of_not_ge hk)
    simp_rw [heq]
    exact continuous_const

/-- Measurable coefficients of a uniformly bounded-degree random polynomial
remain measurable after applying the finite heat series. -/
theorem measurable_heat_coeff (N : Size) (t : ℂ) (q : Ω → Polynomial ℂ) (d : ℕ)
    (hdegree : ∀ ω, (q ω).natDegree ≤ d)
    (hcoeff : ∀ k, Measurable (fun ω => (q ω).coeff k)) (k : ℕ) :
    Measurable (fun ω => (heat N t (q ω)).coeff k) := by
  have heq (ω : Ω) := heat_eq_sum_range N t (q ω) (d / 2 + 1)
    (Nat.add_le_add_right (Nat.div_le_div_right (hdegree ω)) 1)
  simp_rw [heq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  fun_prop

/-- Joint measurability of evaluation follows from the finite coefficient
expansion. No topology or measurable-space instance on polynomials is needed. -/
theorem measurable_polynomial_eval_prod (q : Ω → Polynomial ℂ) (d : ℕ)
    (hdegree : ∀ ω, (q ω).natDegree ≤ d)
    (hcoeff : ∀ k, Measurable (fun ω => (q ω).coeff k)) :
    Measurable (fun x : Ω × ℂ => (q x.1).eval x.2) := by
  have heq (x : Ω × ℂ) := Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (hdegree x.1)) x.2
  simp_rw [heq]
  apply Finset.measurable_fun_sum
  intro k _
  exact ((hcoeff k).comp measurable_fst).mul (measurable_snd.pow_const k)

/-- Actual shifted-matrix heat-characteristic-polynomial coefficients are
measurable whenever the matrix is measurable. -/
theorem measurable_heat_charpoly_coeff (N : Size) (t : ℂ) (A : Mat N)
    (X : Ω → Mat N) (hX : Measurable X) (k : ℕ) :
    Measurable (fun ω => (heat N t (A + X ω).charpoly).coeff k) := by
  apply measurable_heat_coeff N t _ (N : ℕ)
  · intro ω
    simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact le_rfl
  · intro j
    apply (continuous_charpoly_coeff j).measurable.comp
    apply Measurable.of_eval_matrix
    intro i l
    exact measurable_const.add (hX.eval_matrix (i := i) (j := l))

/-- The evaluation map in the Gaussian heat-characteristic-polynomial
application is jointly measurable in the sample and spatial variables. -/
theorem measurable_heat_charpoly_eval_prod (N : Size) (t : ℂ) (A : Mat N)
    (X : Ω → Mat N) (hX : Measurable X) :
    Measurable (fun x : Ω × ℂ => (heat N t (A + X x.1).charpoly).eval x.2) := by
  apply measurable_polynomial_eval_prod (fun ω => heat N t (A + X ω).charpoly) (N : ℕ)
  · intro ω
    exact (natDegree_heat N t _).trans_le (by
      simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact le_rfl)
  · exact measurable_heat_charpoly_coeff N t A X hX

theorem EllipticGaussian.measurable_heat_charpoly_eval_prod
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (hX : EllipticGaussian P N s c X) (A : Mat N) (t : ℂ) :
    Measurable (fun x : Ω × ℂ => (heat N t (A + X x.1).charpoly).eval x.2) :=
  HeatFlow.measurable_heat_charpoly_eval_prod N t A X hX.measurable

end HeatFlow
