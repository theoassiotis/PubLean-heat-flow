module

public import HeatFlow.EllipticMatrixDensity
public import HeatFlow.PolynomialNullSet
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable

@[expose] public section
noncomputable section

open MeasureTheory Polynomial

namespace HeatFlow

/-- The universal resultant of the characteristic polynomial and its derivative,
with the fixed degrees used by characteristic polynomials over complex matrices. -/
def matrixCharacteristicResultant (N : Size) : MvPolynomial (EllipticCoordinateIndex N) ℂ :=
  let p := Matrix.charpoly.univ ℂ (Fin (N : ℕ))
  p.resultant p.derivative (N : ℕ) ((N : ℕ) - 1)

theorem eval_matrixCharacteristicResultant (N : Size) (x : EllipticCoordinateSpace N) :
    MvPolynomial.eval x (matrixCharacteristicResultant N) =
      ((ellipticMatrixCoordinates N).symm x).charpoly.resultant
        ((ellipticMatrixCoordinates N).symm x).charpoly.derivative := by
  unfold matrixCharacteristicResultant
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) x _ = _
  rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map,
    Matrix.charpoly.univ_map_eval₂Hom]
  have he : Matrix.of (Function.curry x) = (ellipticMatrixCoordinates N).symm x := by
    ext i j
    rfl
  rw [he]
  simp only [Polynomial.natDegree_derivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem matrixCharacteristicResultant_ne_zero (N : Size) :
    matrixCharacteristicResultant N ≠ 0 := by
  let d : Fin (N : ℕ) → ℂ := fun i => (i.val : ℂ)
  let A : Mat N := Matrix.diagonal d
  let x := ellipticMatrixCoordinates N A
  have hinj : Function.Injective d := fun i j hij =>
    Fin.ext (Nat.cast_injective (R := ℂ) hij)
  have hsep : A.charpoly.Separable := by
    change (Matrix.charpoly (Matrix.diagonal d)).Separable
    rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
    exact hinj
  intro hz
  have hy := eval_matrixCharacteristicResultant N x
  rw [hz, map_zero] at hy
  simp only [x, MeasurableEquiv.symm_apply_apply] at hy
  exact (Polynomial.resultant_ne_zero _ _ hsep) hy.symm

/-- Repeated roots in the characteristic polynomial form a null set for
entry Lebesgue measure. The separability event is witnessed by an explicit
continuous polynomial in the matrix entries. -/
theorem ae_charpoly_separable_matrixLebesgue (N : Size) :
    ∀ᵐ A ∂ellipticMatrixLebesgue N, A.charpoly.Separable := by
  let p := matrixCharacteristicResultant N
  let e := (ellipticMatrixCoordinates N).symm
  have hs : MeasurableSet {A : Mat N | MvPolynomial.eval (ellipticMatrixCoordinates N A) p ≠ 0} :=
    ((MvPolynomial.continuous_eval p).measurable.comp (ellipticMatrixCoordinates N).measurable)
      (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).measurableSet
  have h : ∀ᵐ A ∂ellipticMatrixLebesgue N, MvPolynomial.eval (ellipticMatrixCoordinates N A) p ≠ 0 := by
    change ∀ᵐ A ∂((volume : Measure (EllipticCoordinateSpace N)).map e),
      MvPolynomial.eval (ellipticMatrixCoordinates N A) p ≠ 0
    rw [ae_map_iff e.measurable.aemeasurable hs]
    simpa only [e, MeasurableEquiv.apply_symm_apply] using
      ae_mvPolynomial_eval_ne_zero_volume p (matrixCharacteristicResultant_ne_zero N)
  filter_upwards [h] with A hA
  rw [show p = matrixCharacteristicResultant N from rfl,
    eval_matrixCharacteristicResultant, MeasurableEquiv.symm_apply_apply] at hA
  exact (Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic A)).mp
    (isUnit_iff_ne_zero.mpr hA)

/-- Strict elliptic Gaussian matrices have simple spectrum almost surely. -/
theorem ae_charpoly_separable_finiteEllipticGaussianLaw (N : Size) (v : ℝ) (c : ℂ)
    (hc : ‖c‖ < v) :
    ∀ᵐ A ∂finiteEllipticGaussianLaw N v c, A.charpoly.Separable := by
  rw [finiteEllipticGaussianLaw_eq_withDensity_matrix N v c hc]
  exact (ae_charpoly_separable_matrixLebesgue N).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

theorem ae_charpoly_roots_nodup_finiteEllipticGaussianLaw (N : Size) (v : ℝ) (c : ℂ)
    (hc : ‖c‖ < v) :
    ∀ᵐ A ∂finiteEllipticGaussianLaw N v c, A.charpoly.roots.Nodup :=
  (ae_charpoly_separable_finiteEllipticGaussianLaw N v c hc).mono
    (fun _ h => Polynomial.nodup_roots h)

end HeatFlow
