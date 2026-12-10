module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
open NormedSpace

namespace HeatFlow

/-- The exponential of a skew-Hermitian matrix is unitary. -/
theorem matrix_exp_mem_unitary_of_star_eq_neg {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℂ} (hK : star K = -K) :
    exp K ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hK)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- The linear variation of a triangular matrix under an exponential change of frame. -/
def exponentialConjugationDerivative (K H : E →L[ℝ] M) (T : M) : E →L[ℝ] M :=
  (ContinuousLinearMap.mulLeftRight ℝ M 1 T).comp K +
    H - (ContinuousLinearMap.mulLeftRight ℝ M T 1).comp K

@[simp]
theorem exponentialConjugationDerivative_apply (K H : E →L[ℝ] M) (T : M) (x : E) :
    exponentialConjugationDerivative K H T x = K x * T - T * K x + H x := by
  simp [exponentialConjugationDerivative, ContinuousLinearMap.mulLeftRight_apply]
  abel

/-- Strict differentiation of the actual matrix exponential conjugation chart at
its center. The matrix norm is the Euclidean operator norm. -/
theorem hasStrictFDerivAt_exponentialConjugation_zero (K H : E →L[ℝ] M) (T : M) :
    HasStrictFDerivAt (fun x : E => exp (K x) * (T + H x) * exp (-(K x)))
      (exponentialConjugationDerivative K H T) 0 := by
  have expAtZero (L : E →L[ℝ] M) :
      HasStrictFDerivAt (fun x => exp (L x)) L 0 := by
    have h0 : HasStrictFDerivAt (fun A : M => exp A) (1 : M →L[ℝ] M) (L 0) := by
      simpa only [map_zero] using (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M))
    simpa only [Function.comp_def, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      using h0.comp (0 : E) L.hasStrictFDerivAt
  have hK := expAtZero K
  have hK' := expAtZero (-K)
  have hH := H.hasStrictFDerivAt (x := (0 : E)) |>.const_add T
  have h := (hK.mul' hH).mul' hK'
  convert h using 1
  ext x : 1
  simp [exponentialConjugationDerivative_apply]
  abel

end HeatFlow
