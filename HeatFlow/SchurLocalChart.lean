module

public import HeatFlow.SchurExponential
public import HeatFlow.SchurDifferential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
open NormedSpace

namespace HeatFlow

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

theorem star_schurSkewOfLower (x : SchurLowerIndex n → ℂ) :
    star (schurSkewOfLower x) = -schurSkewOfLower x := by
  simp only [schurSkewOfLower_apply, star_sub, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, neg_sub]

/-- The unitaries used to vary a Schur frame near its base point. -/
def schurExponentialFrame (x : SchurLowerIndex n → ℂ) : unitary M :=
  ⟨exp (schurSkewOfLower x), matrix_exp_mem_unitary_of_star_eq_neg (star_schurSkewOfLower x)⟩

@[simp] theorem coe_schurExponentialFrame (x : SchurLowerIndex n → ℂ) :
    (schurExponentialFrame x : M) = exp (schurSkewOfLower x) := rfl

/-- Vary the zero-diagonal skew-Hermitian frame and the upper-triangular entries independently. -/
def schurExponentialPerturbation (T : M) (p : SchurCoordinates n) : M :=
  exp (schurSkewOfLower p.1) * (T + schurUpperOfCoordinates p.2) *
    exp (-schurSkewOfLower p.1)

theorem schurExponentialPerturbation_eq_unitary (T : M) (p : SchurCoordinates n) :
    schurExponentialPerturbation T p =
      (schurExponentialFrame p.1 : M) * (T + schurUpperOfCoordinates p.2) *
        star (schurExponentialFrame p.1 : M) := by
  unfold schurExponentialPerturbation
  rw [coe_schurExponentialFrame, star_exp, star_schurSkewOfLower]

@[simp] theorem schurExponentialPerturbation_zero (T : M) :
    schurExponentialPerturbation T 0 = T := by
  simp [schurExponentialPerturbation]

theorem hasStrictFDerivAt_schurExponentialPerturbation (T : M) :
    HasStrictFDerivAt (schurExponentialPerturbation T)
      (schurDifferential T).toContinuousLinearMap 0 := by
  let K : SchurCoordinates n →L[ℝ] M :=
    schurSkewOfLowerCLM.comp (ContinuousLinearMap.fst ℝ (SchurLowerIndex n → ℂ) (SchurUpperIndex n → ℂ))
  let H : SchurCoordinates n →L[ℝ] M :=
    schurUpperOfCoordinatesCLM.comp (ContinuousLinearMap.snd ℝ (SchurLowerIndex n → ℂ) (SchurUpperIndex n → ℂ))
  have h := hasStrictFDerivAt_exponentialConjugation_zero K H T
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro x
    rw [exponentialConjugationDerivative_apply]
    rfl

/-- A local Schur chart at every upper-triangular matrix with distinct diagonal entries.
The source is an open neighborhood of zero in the split lower/upper coordinates. -/
def schurLocalExponentialChart (T : M) (hT : T.IsUpperTriangular)
    (hdiag : Function.Injective fun i => T i i) :
    OpenPartialHomeomorph (SchurCoordinates n) M := by
  let D := schurDifferentialContinuousLinearEquiv T hT hdiag
  have hD : (D : SchurCoordinates n →L[ℝ] M) = (schurDifferential T).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    simp [D]
  have h := hasStrictFDerivAt_schurExponentialPerturbation T
  rw [← hD] at h
  exact h.toOpenPartialHomeomorph (schurExponentialPerturbation T)

theorem zero_mem_schurLocalExponentialChart_source (T : M) (hT : T.IsUpperTriangular)
    (hdiag : Function.Injective fun i => T i i) :
    (0 : SchurCoordinates n) ∈ (schurLocalExponentialChart T hT hdiag).source := by
  unfold schurLocalExponentialChart
  exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

@[simp] theorem schurLocalExponentialChart_apply (T : M) (hT : T.IsUpperTriangular)
    (hdiag : Function.Injective fun i => T i i) (p : SchurCoordinates n) :
    schurLocalExponentialChart T hT hdiag p = schurExponentialPerturbation T p := by
  unfold schurLocalExponentialChart
  rfl

end HeatFlow
