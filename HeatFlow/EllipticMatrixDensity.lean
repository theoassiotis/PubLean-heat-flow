module

public import HeatFlow.EllipticEntryDensity
public import HeatFlow.EllipticQuadraticForm
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace HeatFlow

/-- Matrix Lebesgue measure uses one copy of complex Lebesgue measure per entry. -/
def ellipticMatrixCoordinates (N : Size) : Mat N ≃ᵐ EllipticCoordinateSpace N where
  toFun := flattenEllipticMatrix N
  invFun x := Matrix.of fun i j => x (i,j)
  left_inv A := by ext i j; rfl
  right_inv x := by funext ij; cases ij; rfl
  measurable_toFun := measurable_flattenEllipticMatrix N
  measurable_invFun := by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_pi_apply (i,j)

def ellipticMatrixLebesgue (N : Size) : Measure (Mat N) :=
  (volume : Measure (EllipticCoordinateSpace N)).map (ellipticMatrixCoordinates N).symm

/-- The squared Hilbert–Schmidt norm, in entry coordinates. -/
def ellipticMatrixEnergy (N : Size) (A : Mat N) : ℝ :=
  ∑ ij : EllipticCoordinateIndex N, ‖A ij.1 ij.2‖ ^ 2

/-- Strict elliptic Gaussian matrix density relative to entrywise Lebesgue measure. -/
def ellipticMatrixDensity (N : Size) (v : ℝ) (c : ℂ) (A : Mat N) : ℝ :=
  ((N : ℝ) / (Real.pi * Real.sqrt (v ^ 2 - ‖c‖ ^ 2))) ^ ((N : ℕ) ^ 2) *
    Real.exp (-(N : ℝ) * (v * ellipticMatrixEnergy N A -
      (star c * Matrix.trace (A ^ 2)).re) / (v ^ 2 - ‖c‖ ^ 2))

theorem continuous_ellipticMatrixDensity (N : Size) (v : ℝ) (c : ℂ) :
    Continuous (ellipticMatrixDensity N v c) := by
  unfold ellipticMatrixDensity ellipticMatrixEnergy
  fun_prop

theorem ellipticMatrixDensity_nonneg (N : Size) (v : ℝ) (c : ℂ) (A : Mat N) :
    0 ≤ ellipticMatrixDensity N v c A := by
  unfold ellipticMatrixDensity
  positivity

private theorem sum_pseudo_re (N : Size) (c : ℂ) (y : EllipticCoordinateSpace N) :
    (∑ ij : EllipticCoordinateIndex N, (star (ellipticEntrySignedParameter N c ij) * y ij ^ 2).re) =
      (star c * Matrix.trace (ellipticCoordinateReassembly N y ^ 2)).re := by
  rw [← sum_signed_sq_eq_trace_ellipticCoordinateReassembly N y, Finset.mul_sum, Complex.re_sum]
  congr 1
  funext ij
  unfold ellipticEntrySignedParameter
  split_ifs <;> simp

theorem prod_ellipticEntryDensity_eq_matrixDensity (N : Size) (v : ℝ) (c : ℂ)
    (y : EllipticCoordinateSpace N) :
    (∏ ij : EllipticCoordinateIndex N,
      ellipticEntryDensity N v (ellipticEntrySignedParameter N c ij) (y ij)) =
      ellipticMatrixDensity N v c (ellipticCoordinateReassembly N y) := by
  unfold ellipticEntryDensity ellipticMatrixDensity ellipticMatrixEnergy
  simp_rw [norm_ellipticEntrySignedParameter, Finset.prod_mul_distrib, ← Real.exp_sum]
  have he : ∑ ij : EllipticCoordinateIndex N, ‖ellipticCoordinateReassembly N y ij.1 ij.2‖ ^ 2 =
        ∑ ij : EllipticCoordinateIndex N, ‖y ij‖ ^ 2 := by
    rw [← sum_norm_sq_ellipticEntryReassembly N y]
    refine Finset.sum_congr rfl fun ij _ => ?_
    cases ij
    rfl
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_two (N : ℕ), he]
  congr 2
  simp_rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, ← sum_pseudo_re N c y]
  rw [← Finset.mul_sum]

/-- The actual finite Gaussian matrix law has the trace-form Lebesgue density on
the strict covariance domain. This identity includes the exact normalizing constant. -/
theorem finiteEllipticGaussianLaw_eq_withDensity_matrix (N : Size) (v : ℝ) (c : ℂ)
    (hc : ‖c‖ < v) :
    finiteEllipticGaussianLaw N v c =
      (ellipticMatrixLebesgue N).withDensity
        (fun A => ENNReal.ofReal (ellipticMatrixDensity N v c A)) := by
  let e := ellipticEntryReassemblyEquiv N
  let m := ellipticMatrixCoordinates N
  have he (y : EllipticCoordinateSpace N) :
      m.symm (e y) = ellipticCoordinateReassembly N y := by
    ext i j
    rfl
  have hf : Measurable (fun y => ENNReal.ofReal
      (ellipticMatrixDensity N v c (ellipticCoordinateReassembly N y))) :=
    ((continuous_ellipticMatrixDensity N v c).comp
      (ellipticCoordinateReassembly N).continuous).measurable.ennreal_ofReal
  have hz : (ellipticCoordinateLaw N v c).map e =
      volume.withDensity (fun y => ENNReal.ofReal (ellipticMatrixDensity N v c (m.symm y))) := by
    simp_rw [ellipticCoordinateLaw_eq_withDensity N v c hc,
      prod_ellipticEntryDensity_eq_matrixDensity N v c]
    rw [OV.MatrixModel.map_withDensity_equiv _ e hf]
    have hv : (volume : Measure (EllipticCoordinateSpace N)).map e = volume :=
      ellipticEntryReassembly_map_volume N
    rw [hv]
    congr 1
    funext y
    rw [← he (e.symm y), MeasurableEquiv.apply_symm_apply]
  have hmap := congrArg (Measure.map m.symm) hz
  rw [Measure.map_map m.symm.measurable e.measurable,
    show (m.symm : EllipticCoordinateSpace N → Mat N) ∘ e =
      ellipticCoordinateReassembly N from funext he,
    ellipticCoordinateLaw_map_reassembly N v c hc.le] at hmap
  have hm : Measurable (fun y => ENNReal.ofReal (ellipticMatrixDensity N v c (m.symm y))) :=
    ((continuous_ellipticMatrixDensity N v c).measurable.comp m.symm.measurable).ennreal_ofReal
  rw [OV.MatrixModel.map_withDensity_equiv _ m.symm hm] at hmap
  simpa only [MeasurableEquiv.symm_symm, MeasurableEquiv.symm_apply_apply,
    ellipticMatrixLebesgue, m] using hmap

/-- The density reads directly on any probability space carrying the elliptic contract. -/
theorem EllipticGaussian.map_eq_withDensity_matrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N v c A) (hc : ‖c‖ < v) :
    P.map A = (ellipticMatrixLebesgue N).withDensity
      (fun z => ENNReal.ofReal (ellipticMatrixDensity N v c z)) :=
  hA.map_eq_finiteEllipticGaussianLaw.trans (finiteEllipticGaussianLaw_eq_withDensity_matrix N v c hc)

end HeatFlow
