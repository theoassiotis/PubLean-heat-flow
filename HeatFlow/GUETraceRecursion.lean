module

public import HeatFlow.GUETraceSteinRecursion
import Mathlib.Tactic.Ring

/-!
Exact finite trace Schwinger--Dyson recursion for arXiv:2608.05185v2, §5.
The polynomial Stein input is proved for the actual law in the imported module.
Products of traces stay inside the expectation; no concentration, factorization,
or limiting spectral law is asserted here.
-/

@[expose] public section
noncomputable section
open MeasureTheory MvPolynomial
namespace HeatFlow

/-- The universal matrix whose variables are its ordered entries. -/
def matrixPolynomialVariables (N : Size) :
    Matrix (Fin (N : ℕ)) (Fin (N : ℕ)) (MvPolynomial (EllipticCoordinateIndex N) ℂ) :=
  fun i j => X (i,j)

@[simp] theorem eval_matrixPolynomialVariables_pow (N : Size) (A : Mat N)
    (k : ℕ) (i j : Fin (N : ℕ)) :
    eval (fun ij => A ij.1 ij.2) ((matrixPolynomialVariables N ^ k) i j) =
      (A ^ k) i j := by
  have hm : (matrixPolynomialVariables N).map (eval (fun ij => A ij.1 ij.2)) = A := by
    ext i j; simp [matrixPolynomialVariables]
  have he := Matrix.map_pow (matrixPolynomialVariables N) (eval (fun ij : EllipticCoordinateIndex N => A ij.1 ij.2)) k
  rw [hm] at he
  exact congrArg (fun M => M i j) he

/-- Formal entry derivative of a matrix power, with every insertion position retained. -/
theorem pderiv_matrixPolynomialVariables_pow (N : Size) (k : ℕ)
    (a b i j : Fin (N : ℕ)) :
    pderiv (a,b) ((matrixPolynomialVariables N ^ k) i j) =
      ∑ r ∈ Finset.range k, (matrixPolynomialVariables N ^ r) i a *
        (matrixPolynomialVariables N ^ (k - 1 - r)) b j := by
  let U := matrixPolynomialVariables N
  change pderiv (a,b) ((U ^ k) i j) = _
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Finset.range_zero, Finset.sum_empty]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, map_sum]
    simp_rw [pderiv_mul, ih]
    rw [Finset.sum_add_distrib]
    have hnew : (∑ l, (U ^ k) i l * pderiv (a,b) (U l j)) =
        (U ^ k) i a * (U ^ 0) b j := by
      simp [U, matrixPolynomialVariables, pderiv_X, Pi.single_apply,
        Prod.mk.injEq, ite_and, mul_ite, Matrix.one_apply, eq_comm]
    rw [hnew, Finset.sum_range_succ]
    congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r hr
      have hexp : k - 1 - r + 1 = k + 1 - 1 - r := by
        have := Finset.mem_range.mp hr; omega
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [← Matrix.mul_apply, ← pow_succ, hexp]
    · simp [U]

/-- Exact derivative contraction underlying the finite trace Schwinger--Dyson recursion. -/
theorem sum_pderiv_matrixPolynomialVariables_pow (N : Size) (k : ℕ) :
    (∑ i, ∑ j, pderiv (j,i) ((matrixPolynomialVariables N ^ k) j i)) =
      ∑ r ∈ Finset.range k, Matrix.trace (matrixPolynomialVariables N ^ r) *
        Matrix.trace (matrixPolynomialVariables N ^ (k - 1 - r)) := by
  simp only [pderiv_matrixPolynomialVariables_pow]
  calc
    _ = ∑ i, ∑ r ∈ Finset.range k, ∑ j,
        (matrixPolynomialVariables N ^ r) j j *
          (matrixPolynomialVariables N ^ (k - 1 - r)) i i := by
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
    _ = ∑ r ∈ Finset.range k, ∑ i, ∑ j,
        (matrixPolynomialVariables N ^ r) j j *
          (matrixPolynomialVariables N ^ (k - 1 - r)) i i := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro r _
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]

/-- Polynomial evaluation of a matrix trace power. -/
@[simp] theorem eval_trace_matrixPolynomialVariables_pow (N : Size) (A : Mat N) (k : ℕ) :
    eval (fun ij => A ij.1 ij.2) (Matrix.trace (matrixPolynomialVariables N ^ k)) =
      Matrix.trace (A ^ k) := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, eval_matrixPolynomialVariables_pow]

/-- Finite sums of matrix polynomials can be integrated without extra moment premises. -/
theorem EllipticGaussian.integral_eval_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ} {X : Ω → Mat N}
    (hX : EllipticGaussian P N v c X) (s : Finset ι)
    (p : ι → MvPolynomial (EllipticCoordinateIndex N) ℂ) :
    (∫ ω, eval (fun ij => X ω ij.1 ij.2) (∑ i ∈ s, p i) ∂P) =
      ∑ i ∈ s, ∫ ω, eval (fun ij => X ω ij.1 ij.2) (p i) ∂P := by
  have := hX.isProbabilityMeasure
  simp only [map_sum]
  exact integral_finsetSum _ fun i _ =>
    (hX.allFiniteLp_polynomial (p i) 1 (by norm_num)).integrable (by norm_num)

/-- Exact unnormalized finite trace recursion for the elliptic Gaussian law. -/
theorem EllipticGaussian.integral_trace_pow_succ_recursion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ}
    {X : Ω → Mat N} (hX : EllipticGaussian P N v c X) (k : ℕ) :
    (∫ ω, Matrix.trace (X ω ^ (k + 1)) ∂P) =
      c / (N : ℕ) * ∑ r ∈ Finset.range k,
        ∫ ω, Matrix.trace (X ω ^ r) * Matrix.trace (X ω ^ (k - 1 - r)) ∂P := by
  let U := matrixPolynomialVariables N
  have ht : Matrix.trace (U ^ (k+1)) = ∑ i, ∑ j, MvPolynomial.X (i,j) * (U ^ k) j i := by
    rw [pow_succ']
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rfl
  have he : (∫ ω, Matrix.trace (X ω ^ (k+1)) ∂P) =
      ∑ i, ∑ j, ∫ ω, X ω i j * eval (fun ij => X ω ij.1 ij.2) ((U ^ k) j i) ∂P := by
    conv_lhs => enter [2, ω]; rw [← eval_trace_matrixPolynomialVariables_pow, ht]
    rw [hX.integral_eval_finset_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [hX.integral_eval_finset_sum]
    simp only [map_mul, eval_X]
  rw [he]
  simp_rw [hX.integral_polynomial_entry_stein, ← Finset.mul_sum]
  congr 1
  calc
    _ = ∫ ω, eval (fun ij => X ω ij.1 ij.2)
        (∑ i, ∑ j, pderiv (j,i) ((U ^ k) j i)) ∂P := by
      rw [hX.integral_eval_finset_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [hX.integral_eval_finset_sum]
    _ = _ := by
      rw [sum_pderiv_matrixPolynomialVariables_pow, hX.integral_eval_finset_sum]
      simp only [map_mul, eval_trace_matrixPolynomialVariables_pow]

/-- Normalized power trace, with the ordinary positive matrix size in the denominator. -/
def normalizedPowerTrace (N : Size) (k : ℕ) (A : Mat N) : ℂ :=
  Matrix.trace (A ^ k) / (N : ℂ)

/-- All finite moments of every power trace are automatic under the law. -/
theorem EllipticGaussian.allFiniteLp_trace_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ} {X : Ω → Mat N}
    (hX : EllipticGaussian P N v c X) (k : ℕ) :
    AllFiniteLp P (fun ω => Matrix.trace (X ω ^ k)) := by
  simpa only [eval_trace_matrixPolynomialVariables_pow] using
    hX.allFiniteLp_polynomial (Matrix.trace (matrixPolynomialVariables N ^ k))

/-- Exact normalized finite trace recursion; the expectation of the trace product remains intact. -/
theorem EllipticGaussian.integral_normalizedPowerTrace_succ_recursion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ}
    {X : Ω → Mat N} (hX : EllipticGaussian P N v c X) (k : ℕ) :
    (∫ ω, normalizedPowerTrace N (k+1) (X ω) ∂P) =
      c * ∑ r ∈ Finset.range k, ∫ ω,
        normalizedPowerTrace N r (X ω) * normalizedPowerTrace N (k - 1 - r) (X ω) ∂P := by
  simp only [normalizedPowerTrace, div_mul_div_comm, integral_div]
  rw [hX.integral_trace_pow_succ_recursion, ← Finset.sum_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact finite trace recursion on the actual canonical normalized GUE law. -/
theorem integral_finiteGUELaw_normalizedPowerTrace_succ_recursion
    (N : Size) (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    (∫ A : Mat N, normalizedPowerTrace N (k+1) A ∂finiteGUELaw N s) =
      (s : ℂ) * ∑ r ∈ Finset.range k, ∫ A : Mat N,
        normalizedPowerTrace N r A * normalizedPowerTrace N (k - 1 - r) A ∂finiteGUELaw N s := by
  have hc (r : ℕ) : Continuous (normalizedPowerTrace N r) := by
    unfold normalizedPowerTrace; fun_prop
  rw [finiteGUELaw, integral_map (measurable_finiteGUE N s).aemeasurable (hc _).measurable.aestronglyMeasurable]
  simp_rw [integral_map (measurable_finiteGUE N s).aemeasurable
    (show Measurable (fun A : Mat N => normalizedPowerTrace N _ A * normalizedPowerTrace N _ A) from
      (hc _).measurable.mul (hc _).measurable).aestronglyMeasurable]
  exact (finiteGUE_elliptic N s hs).integral_normalizedPowerTrace_succ_recursion k

end HeatFlow
