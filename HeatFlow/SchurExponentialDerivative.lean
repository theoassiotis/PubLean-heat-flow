module

public import HeatFlow.SchurLocalChart
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.NoncommRing

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator RightActions
open NormedSpace

namespace HeatFlow

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "L" => (SchurLowerIndex n → ℂ)
local notation "U" => (SchurUpperIndex n → ℂ)

private theorem analyticAt_real_matrixExp (A : M) : AnalyticAt ℝ (exp : M → M) A := by
  apply analyticAt_exp_of_mem_ball (𝕂 := ℝ) A
  rw [expSeries_radius_eq_top]
  exact edist_lt_top _ _

def schurExponentialFrameMatrix (k : L) : M := exp (schurSkewOfLower k)
def schurExponentialInverseFrameMatrix (k : L) : M := exp (-schurSkewOfLower k)

private theorem analyticAt_schurExponentialFrameMatrix (k : L) : AnalyticAt ℝ schurExponentialFrameMatrix k := by
  exact (analyticAt_real_matrixExp (schurSkewOfLower k)).comp
    (schurSkewOfLowerCLM.analyticAt k)

private theorem analyticAt_schurExponentialInverseFrameMatrix (k : L) : AnalyticAt ℝ schurExponentialInverseFrameMatrix k := by
  have h : AnalyticAt ℝ (fun z : L => -schurSkewOfLower z) k :=
    (-schurSkewOfLowerCLM).analyticAt k
  exact (analyticAt_real_matrixExp (-schurSkewOfLower k)).comp
    (f := fun z : L => -schurSkewOfLower z) h

private theorem schurExponentialInverseFrameMatrix_eq_star (k : L) : schurExponentialInverseFrameMatrix k = star (schurExponentialFrameMatrix k) := by
  rw [schurExponentialFrameMatrix, schurExponentialInverseFrameMatrix, star_exp, star_schurSkewOfLower]

private theorem frame_inv_mul (k : L) : schurExponentialInverseFrameMatrix k * schurExponentialFrameMatrix k = 1 := by
  rw [schurExponentialInverseFrameMatrix_eq_star]
  exact Unitary.coe_star_mul_self (schurExponentialFrame k)

private theorem frame_mul_inv (k : L) : schurExponentialFrameMatrix k * schurExponentialInverseFrameMatrix k = 1 := by
  rw [schurExponentialInverseFrameMatrix_eq_star]
  exact Unitary.coe_mul_star_self (schurExponentialFrame k)

/-- The angular derivative in the moving unitary frame is independent of the
upper-triangular parameters. -/
def schurExponentialAngularDerivative (k : L) : L →L[ℝ] M :=
  (ContinuousLinearMap.mulLeftRight ℝ M (schurExponentialInverseFrameMatrix k) 1).comp
    (fderiv ℝ schurExponentialFrameMatrix k)

theorem continuous_schurExponentialAngularDerivative :
    Continuous (schurExponentialAngularDerivative (n := n)) := by
  have hQ : AnalyticOnNhd ℝ (schurExponentialFrameMatrix (n := n)) Set.univ :=
    fun k _ => analyticAt_schurExponentialFrameMatrix k
  have hQ' : ContDiff ℝ 1 (schurExponentialFrameMatrix (n := n)) := hQ.contDiff
  have hR : Continuous (schurExponentialInverseFrameMatrix (n := n)) :=
    continuous_iff_continuousAt.mpr fun k =>
      (analyticAt_schurExponentialInverseFrameMatrix k).continuousAt
  apply continuous_clm_apply.mpr
  intro h
  simp only [schurExponentialAngularDerivative, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, mul_one]
  exact hR.mul ((hQ'.continuous_fderiv (by simp)).clm_apply continuous_const)

private theorem inverseFrameDerivative_apply (k h : L) :
    fderiv ℝ schurExponentialInverseFrameMatrix k h =
      -(schurExponentialAngularDerivative k h * schurExponentialInverseFrameMatrix k) := by
  have hs := (analyticAt_schurExponentialInverseFrameMatrix k).differentiableAt.hasFDerivAt.mul'
    (analyticAt_schurExponentialFrameMatrix k).differentiableAt.hasFDerivAt
  have hconst : schurExponentialInverseFrameMatrix * schurExponentialFrameMatrix = (fun _ : L => (1 : M)) :=
    funext frame_inv_mul
  rw [hconst] at hs
  have hzero := hs.unique (hasFDerivAt_const (1 : M) k)
  have hh := congrArg (fun d : L →L[ℝ] M => d h) hzero
  change schurExponentialInverseFrameMatrix k * fderiv ℝ schurExponentialFrameMatrix k h +
    fderiv ℝ schurExponentialInverseFrameMatrix k h * schurExponentialFrameMatrix k = 0 at hh
  have hhh := congrArg (fun B : M => B * schurExponentialInverseFrameMatrix k) hh
  rw [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc
    (fderiv ℝ schurExponentialInverseFrameMatrix k h), frame_mul_inv, Matrix.mul_one] at hhh
  have hd : schurExponentialAngularDerivative k h =
      schurExponentialInverseFrameMatrix k * fderiv ℝ schurExponentialFrameMatrix k h := by
    simp [schurExponentialAngularDerivative, ContinuousLinearMap.mulLeftRight_apply]
  rw [hd]
  rw [add_comm] at hhh
  exact eq_neg_of_add_eq_zero_left hhh

/-- The uncentered exponential Schur map in the original matrix coordinates. -/
def schurExponentialMap (p : SchurCoordinates n) : M :=
  schurExponentialFrameMatrix p.1 * schurUpperOfCoordinates p.2 * schurExponentialInverseFrameMatrix p.1

theorem schurExponentialMap_eq_unitary (p : SchurCoordinates n) :
    schurExponentialMap p =
      (schurExponentialFrame p.1 : M) * schurUpperOfCoordinates p.2 *
        star (schurExponentialFrame p.1 : M) := by
  rw [schurExponentialMap, schurExponentialInverseFrameMatrix_eq_star]
  rfl

/-- The ordinary derivative at any chart parameter, expressed by the angular
commutator plus upper insertion and returned to the ambient frame. -/
theorem hasFDerivAt_schurExponentialMap (p : SchurCoordinates n) :
    HasFDerivAt schurExponentialMap
      ((ContinuousLinearMap.mulLeftRight ℝ M (schurExponentialFrameMatrix p.1) (schurExponentialInverseFrameMatrix p.1)).comp
        (exponentialConjugationDerivative
          ((schurExponentialAngularDerivative p.1).comp (ContinuousLinearMap.fst ℝ L U))
          (schurUpperOfCoordinatesCLM.comp (ContinuousLinearMap.snd ℝ L U))
          (schurUpperOfCoordinates p.2))) p := by
  have hQ := (analyticAt_schurExponentialFrameMatrix p.1).differentiableAt.hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ L U).hasFDerivAt
  have hR := (analyticAt_schurExponentialInverseFrameMatrix p.1).differentiableAt.hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ L U).hasFDerivAt
  have hT := (schurUpperOfCoordinatesCLM.comp (ContinuousLinearMap.snd ℝ L U)).hasFDerivAt (x := p)
  have hh := (hQ.mul' hT).mul' hR
  convert hh using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro h
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
      exponentialConjugationDerivative_apply]
    change _ = schurExponentialFrameMatrix p.1 * schurUpperOfCoordinates p.2 *
        fderiv ℝ schurExponentialInverseFrameMatrix p.1 h.1 +
      (schurExponentialFrameMatrix p.1 * schurUpperOfCoordinates h.2 +
        fderiv ℝ schurExponentialFrameMatrix p.1 h.1 * schurUpperOfCoordinates p.2) *
        schurExponentialInverseFrameMatrix p.1
    rw [inverseFrameDerivative_apply]
    have hframe : schurExponentialFrameMatrix p.1 * schurExponentialAngularDerivative p.1 h.1 =
        fderiv ℝ schurExponentialFrameMatrix p.1 h.1 := by
      simp [schurExponentialAngularDerivative, ContinuousLinearMap.mulLeftRight_apply,
        ← Matrix.mul_assoc, frame_mul_inv]
    rw [← hframe]
    change schurExponentialFrameMatrix p.1 *
      (schurExponentialAngularDerivative p.1 h.1 * schurUpperOfCoordinates p.2 -
        schurUpperOfCoordinates p.2 * schurExponentialAngularDerivative p.1 h.1 +
        schurUpperOfCoordinates h.2) * schurExponentialInverseFrameMatrix p.1 = _
    noncomm_ring

end HeatFlow
