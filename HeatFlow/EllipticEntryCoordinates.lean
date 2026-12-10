module

public import HeatFlow.EllipticGaussianCoordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory

namespace HeatFlow

/-- Flatten the matrix entries in the same ordered pair coordinates as the scalar factors. -/
def flattenEllipticMatrix (N : Size) (A : Mat N) : EllipticCoordinateSpace N :=
  fun ij => A ij.1 ij.2

theorem measurable_flattenEllipticMatrix (N : Size) : Measurable (flattenEllipticMatrix N) := by
  unfold flattenEllipticMatrix
  fun_prop

/-- The reassembly on a common coordinate space. Each off-diagonal block is a
real symmetric two-by-two orthogonal matrix. -/
def ellipticEntryReassembly (N : Size) :
    EllipticCoordinateSpace N →L[ℝ] EllipticCoordinateSpace N where
  toFun y := flattenEllipticMatrix N (ellipticCoordinateReassembly N y)
  map_add' x y := by rw [map_add]; rfl
  map_smul' r x := by rw [map_smul]; rfl
  cont := by
    apply continuous_pi
    intro ij
    exact (continuous_apply ij.2).comp
      ((continuous_apply ij.1).comp (ellipticCoordinateReassembly N).continuous)

@[simp]
theorem ellipticEntryReassembly_apply (N : Size) (y : EllipticCoordinateSpace N)
    (i j : Fin (N : ℕ)) :
    ellipticEntryReassembly N y (i,j) = ellipticCoordinateReassembly N y i j := rfl

theorem ellipticEntryReassembly_upper (N : Size) (y : EllipticCoordinateSpace N)
    {i j : Fin (N : ℕ)} (hij : i < j) :
    ellipticEntryReassembly N y (i,j) =
      ellipticCoordinateScale * (y (i,j) + y (j,i)) := by
  rw [ellipticEntryReassembly_apply, ellipticCoordinateReassembly_upper N y i j hij]
  simp only [ellipticCoordinateScale, div_eq_mul_inv]
  ring

theorem ellipticEntryReassembly_lower (N : Size) (y : EllipticCoordinateSpace N)
    {i j : Fin (N : ℕ)} (hji : j < i) :
    ellipticEntryReassembly N y (i,j) =
      ellipticCoordinateScale * (y (j,i) - y (i,j)) := by
  rw [ellipticEntryReassembly_apply, ellipticCoordinateReassembly_lower N y i j hji]
  simp only [ellipticCoordinateScale, div_eq_mul_inv]
  ring

theorem ellipticEntryReassembly_involutive (N : Size) :
    Function.Involutive (ellipticEntryReassembly N) := by
  intro y
  funext ij
  obtain ⟨i,j⟩ := ij
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ellipticEntryReassembly_upper N _ h,
      ellipticEntryReassembly_upper N y h, ellipticEntryReassembly_lower N y h]
    linear_combination 2 * y (i,j) * ellipticCoordinateScale_sq
  · simp [ellipticCoordinateAlpha, ellipticCoordinateBeta]
  · rw [ellipticEntryReassembly_lower N _ h,
      ellipticEntryReassembly_upper N y h, ellipticEntryReassembly_lower N y h]
    linear_combination 2 * y (i,j) * ellipticCoordinateScale_sq

theorem abs_det_ellipticEntryReassembly (N : Size) :
    |LinearMap.det (ellipticEntryReassembly N :
      EllipticCoordinateSpace N →ₗ[ℝ] EllipticCoordinateSpace N)| = 1 := by
  let L : EllipticCoordinateSpace N →ₗ[ℝ] EllipticCoordinateSpace N :=
    ellipticEntryReassembly N
  have h : L.comp L = LinearMap.id := by
    apply LinearMap.ext
    intro y
    exact ellipticEntryReassembly_involutive N y
  change |LinearMap.det L| = 1
  have hdet : (LinearMap.det L) ^ 2 = 1 := by
    rw [pow_two, ← LinearMap.det_comp, h, LinearMap.det_id]
  have habs : |LinearMap.det L| ^ 2 = 1 := by simpa only [sq_abs] using hdet
  nlinarith [abs_nonneg (LinearMap.det L)]

/-- Product complex Lebesgue measure is unchanged by the signed-coordinate reassembly. -/
theorem ellipticEntryReassembly_map_volume (N : Size) :
    (volume : Measure (EllipticCoordinateSpace N)).map (ellipticEntryReassembly N) = volume := by
  let L : EllipticCoordinateSpace N →ₗ[ℝ] EllipticCoordinateSpace N :=
    ellipticEntryReassembly N
  have ha : |LinearMap.det L| = 1 := abs_det_ellipticEntryReassembly N
  have hn : LinearMap.det L ≠ 0 := by
    intro h
    simp [h] at ha
  change (volume : Measure (EllipticCoordinateSpace N)).map L = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,
    abs_inv, ha, inv_one, ENNReal.ofReal_one, one_smul]

/-- A measurable involution for changing variables in the coordinate density. -/
def ellipticEntryReassemblyEquiv (N : Size) :
    EllipticCoordinateSpace N ≃ᵐ EllipticCoordinateSpace N where
  toEquiv := Function.Involutive.toPerm _ (ellipticEntryReassembly_involutive N)
  measurable_toFun := (ellipticEntryReassembly N).continuous.measurable
  measurable_invFun := (ellipticEntryReassembly N).continuous.measurable

@[simp]
theorem ellipticEntryReassemblyEquiv_symm_apply (N : Size) (y : EllipticCoordinateSpace N) :
    (ellipticEntryReassemblyEquiv N).symm y = ellipticEntryReassembly N y := rfl

end HeatFlow
