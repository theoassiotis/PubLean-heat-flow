module

public import HeatFlow.GaussianIntegrability
public import Mathlib.Probability.Distributions.Gaussian.CharFun

import Mathlib.Tactic.Ring

/-! The jointly real Gaussian matrix law is determined by the two complex covariances
of Eq. (1). Real and imaginary coordinates are transported to a finite Euclidean space;
no norm is chosen on the source matrix space. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HeatFlow

/-- Select the real coordinate (`false`) or imaginary coordinate (`true`). -/
def complexRealCoordinate (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

/-- Recover real-coordinate second moments from conjugated and unconjugated complex moments. -/
def complexRealSecondMoment (b d : Bool) (a c : ℂ) : ℝ :=
  match b, d with
  | false, false => (a.re + c.re) / 2
  | false, true => (c.im - a.im) / 2
  | true, false => (c.im + a.im) / 2
  | true, true => (a.re - c.re) / 2

/-- A direct scalar identity behind real covariance recovery. -/
theorem complexRealCoordinate_mul (b d : Bool) (z w : ℂ) :
    complexRealCoordinate b z * complexRealCoordinate d w =
      complexRealSecondMoment b d (z * star w) (z * w) := by
  cases b <;> cases d <;>
    simp only [complexRealCoordinate, complexRealSecondMoment, Bool.false_eq_true,
      ↓reduceIte, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im] <;> ring

private theorem integral_complex_re {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f P) :
    (∫ ω, (f ω).re ∂P) = (∫ ω, f ω ∂P).re :=
  Complex.reCLM.integral_comp_comm hf

private theorem integral_complex_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f P) :
    (∫ ω, (f ω).im ∂P) = (∫ ω, f ω ∂P).im :=
  Complex.imCLM.integral_comp_comm hf

/-- Coordinate-product integrals depend only on the two complex second moments. -/
theorem integral_complexRealCoordinate_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f g : Ω → ℂ) (b d : Bool)
    (hstar : Integrable (fun ω => f ω * star (g ω)) P)
    (hmul : Integrable (fun ω => f ω * g ω) P) :
    (∫ ω, complexRealCoordinate b (f ω) * complexRealCoordinate d (g ω) ∂P) =
      complexRealSecondMoment b d (∫ ω, f ω * star (g ω) ∂P)
        (∫ ω, f ω * g ω ∂P) := by
  have hsr : Integrable (fun ω => (f ω * star (g ω)).re) P := hstar.re
  have hsi : Integrable (fun ω => (f ω * star (g ω)).im) P := hstar.im
  have hmr : Integrable (fun ω => (f ω * g ω).re) P := hmul.re
  have hmi : Integrable (fun ω => (f ω * g ω).im) P := hmul.im
  simp_rw [complexRealCoordinate_mul]
  cases b <;> cases d <;> simp only [complexRealSecondMoment]
  · rw [integral_div,
      integral_add (f := fun ω => (f ω * star (g ω)).re)
        (g := fun ω => (f ω * g ω).re) hsr hmr,
      integral_complex_re hstar, integral_complex_re hmul]
  · rw [integral_div,
      integral_sub (f := fun ω => (f ω * g ω).im)
        (g := fun ω => (f ω * star (g ω)).im) hmi hsi,
      integral_complex_im hmul, integral_complex_im hstar]
  · rw [integral_div,
      integral_add (f := fun ω => (f ω * g ω).im)
        (g := fun ω => (f ω * star (g ω)).im) hmi hsi,
      integral_complex_im hmul, integral_complex_im hstar]
  · rw [integral_div,
      integral_sub (f := fun ω => (f ω * star (g ω)).re)
        (g := fun ω => (f ω * g ω).re) hsr hmr,
      integral_complex_re hstar, integral_complex_re hmul]

/-- Finite moments of each real or imaginary entry coordinate. -/
theorem EllipticGaussian.memLp_realCoordinate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (p : ℝ≥0∞) (hp : p ≠ ∞)
    (i j : Fin (N : ℕ)) (b : Bool) :
    MemLp (fun ω => complexRealCoordinate b (X ω i j)) p P := by
  cases b
  · exact (h.memLp_entry p hp i j).re
  · exact (h.memLp_entry p hp i j).im

/-- Centering of every real or imaginary entry coordinate. -/
theorem EllipticGaussian.integral_realCoordinate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (i j : Fin (N : ℕ)) (b : Bool) :
    (∫ ω, complexRealCoordinate b (X ω i j) ∂P) = 0 := by
  cases b
  · change (∫ ω, (X ω i j).re ∂P) = 0
    exact (integral_complex_re (h.integrable_entry i j)).trans (by rw [h.centered]; rfl)
  · change (∫ ω, (X ω i j).im ∂P) = 0
    exact (integral_complex_im (h.integrable_entry i j)).trans (by rw [h.centered]; rfl)

/-- The covariance and pseudocovariance together determine all real second moments. -/
theorem EllipticGaussian.realCoordinate_secondMoment_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {N : Size} {s : ℝ} {c : ℂ}
    {X : Ω → Mat N} {Y : Ω' → Mat N}
    (hX : EllipticGaussian P N s c X) (hY : EllipticGaussian Q N s c Y)
    (i j k l : Fin (N : ℕ)) (b d : Bool) :
    (∫ ω, complexRealCoordinate b (X ω i j) * complexRealCoordinate d (X ω k l) ∂P) =
      ∫ ω, complexRealCoordinate b (Y ω i j) * complexRealCoordinate d (Y ω k l) ∂Q := by
  rw [integral_complexRealCoordinate_mul P _ _ b d (hX.integrable_entry_mul_star i j k l)
      (hX.integrable_entry_mul i j k l),
    integral_complexRealCoordinate_mul Q _ _ b d (hY.integrable_entry_mul_star i j k l)
      (hY.integrable_entry_mul i j k l),
    hX.covariance, hY.covariance, hX.pseudocovariance, hY.pseudocovariance]

/-- Indices for the `2N²` real coordinates of a complex matrix. -/
abbrev MatrixRealIndex (N : Size) := Fin (N : ℕ) × Fin (N : ℕ) × Bool

/-- A real or imaginary scalar coordinate as a real continuous linear functional. -/
def complexRealCoordinateCLM (b : Bool) : ℂ →L[ℝ] ℝ :=
  if b then Complex.imCLM else Complex.reCLM

@[simp] theorem complexRealCoordinateCLM_apply (b : Bool) (z : ℂ) :
    complexRealCoordinateCLM b z = complexRealCoordinate b z := by
  cases b <;> rfl

/-- The complete real-coordinate encoding of a matrix into a Euclidean space. -/
def matrixRealCoordinatesCLM (N : Size) :
    Mat N →L[ℝ] EuclideanSpace ℝ (MatrixRealIndex N) :=
  (EuclideanSpace.equiv (MatrixRealIndex N) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun q =>
      (complexRealCoordinateCLM q.2.2).comp (matrixEntryRealCLM N q.1 q.2.1))

@[simp] theorem matrixRealCoordinatesCLM_apply (N : Size) (A : Mat N)
    (q : MatrixRealIndex N) :
    matrixRealCoordinatesCLM N A q = complexRealCoordinate q.2.2 (A q.1 q.2.1) := by
  change complexRealCoordinateCLM q.2.2 (A q.1 q.2.1) = _
  exact complexRealCoordinateCLM_apply _ _

/-- Recover a complex matrix from its real and imaginary coordinates. -/
def matrixFromRealCoordinates (N : Size) (v : EuclideanSpace ℝ (MatrixRealIndex N)) : Mat N :=
  fun i j => Complex.measurableEquivRealProd.symm (v (i, j, false), v (i, j, true))

@[simp] theorem matrixFromRealCoordinates_toCoordinates (N : Size) (A : Mat N) :
    matrixFromRealCoordinates N (matrixRealCoordinatesCLM N A) = A := by
  ext i j
  rfl

theorem measurable_matrixFromRealCoordinates (N : Size) :
    Measurable (matrixFromRealCoordinates N) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    (((EuclideanSpace.proj (i, j, false)).continuous.measurable).prodMk
      (EuclideanSpace.proj (i, j, true)).continuous.measurable)

/-- The Euclidean coordinate law is Gaussian. -/
theorem EllipticGaussian.isGaussian_realCoordinates {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) :
    IsGaussian (P.map (matrixRealCoordinatesCLM N ∘ X)) := by
  have : IsGaussian (P.map X) := h.jointly_real_gaussian
  rw [← Measure.map_map (matrixRealCoordinatesCLM N).continuous.measurable h.measurable]
  exact isGaussian_map_of_measurable (matrixRealCoordinatesCLM N).continuous.measurable

/-- The Euclidean coordinate law is centered. -/
theorem EllipticGaussian.integral_realCoordinates {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) :
    (∫ v, v ∂P.map (matrixRealCoordinatesCLM N ∘ X)) = 0 := by
  have : IsGaussian (P.map (matrixRealCoordinatesCLM N ∘ X)) := h.isGaussian_realCoordinates
  ext q
  have hp := (EuclideanSpace.proj q).integral_comp_comm
    (show Integrable id (P.map (matrixRealCoordinatesCLM N ∘ X)) from IsGaussian.integrable_id)
  change (EuclideanSpace.proj q)
    (∫ v, id v ∂P.map (matrixRealCoordinatesCLM N ∘ X)) = 0
  rw [← hp]
  simp only [id_eq]
  rw [integral_map (μ := P) ((matrixRealCoordinatesCLM N).continuous.measurable.comp h.measurable).aemeasurable
    (EuclideanSpace.proj q).continuous.aestronglyMeasurable]
  change (∫ ω, matrixRealCoordinatesCLM N (X ω) q ∂P) = 0
  simp only [matrixRealCoordinatesCLM_apply]
  exact h.integral_realCoordinate q.1 q.2.1 q.2.2

/-- The two complex covariance formulas determine the covariances of all real coordinates. -/
theorem EllipticGaussian.realCoordinate_covariance_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {N : Size} {s : ℝ} {c : ℂ}
    {X : Ω → Mat N} {Y : Ω' → Mat N}
    (hX : EllipticGaussian P N s c X) (hY : EllipticGaussian Q N s c Y)
    (i j k l : Fin (N : ℕ)) (b d : Bool) :
    ProbabilityTheory.covariance (fun ω => complexRealCoordinate b (X ω i j))
      (fun ω => complexRealCoordinate d (X ω k l)) P =
    ProbabilityTheory.covariance (fun ω => complexRealCoordinate b (Y ω i j))
      (fun ω => complexRealCoordinate d (Y ω k l)) Q := by
  unfold ProbabilityTheory.covariance
  rw [hX.integral_realCoordinate i j b, hX.integral_realCoordinate k l d,
    hY.integral_realCoordinate i j b, hY.integral_realCoordinate k l d]
  simpa only [sub_zero] using hX.realCoordinate_secondMoment_eq hY i j k l b d

/-- An explicit function-level form of the real-coordinate encoding. -/
theorem matrixRealCoordinatesCLM_eq_toLp (N : Size) (A : Mat N) :
    matrixRealCoordinatesCLM N A =
      WithLp.toLp 2 (fun q : MatrixRealIndex N =>
        complexRealCoordinate q.2.2 (A q.1 q.2.1)) := by
  ext q
  exact matrixRealCoordinatesCLM_apply N A q

/-- The Euclidean coordinate laws have the same covariance bilinear form whenever
both complex covariance parameters agree. -/
theorem EllipticGaussian.covarianceBilin_realCoordinates_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {N : Size} {s : ℝ} {c : ℂ}
    {X : Ω → Mat N} {Y : Ω' → Mat N}
    (hX : EllipticGaussian P N s c X) (hY : EllipticGaussian Q N s c Y) :
    covarianceBilin (P.map (matrixRealCoordinatesCLM N ∘ X)) =
      covarianceBilin (Q.map (matrixRealCoordinatesCLM N ∘ Y)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hY.isProbabilityMeasure
  have hx (q : MatrixRealIndex N) := hX.memLp_realCoordinate 2 (by simp) q.1 q.2.1 q.2.2
  have hy (q : MatrixRealIndex N) := hY.memLp_realCoordinate 2 (by simp) q.1 q.2.1 q.2.2
  ext v w
  simp only [Function.comp_def, matrixRealCoordinatesCLM_eq_toLp]
  rw [covarianceBilin_apply_pi hx, covarianceBilin_apply_pi hy]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  rw [hX.realCoordinate_covariance_eq hY q.1 q.2.1 r.1 r.2.1 q.2.2 r.2.2]

/-- The centered jointly real Gaussian matrix law is determined by both covariance
parameters in Eq. (1), even on different underlying probability spaces. -/
theorem EllipticGaussian.map_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {N : Size} {s : ℝ} {c : ℂ}
    {X : Ω → Mat N} {Y : Ω' → Mat N}
    (hX : EllipticGaussian P N s c X) (hY : EllipticGaussian Q N s c Y) :
    P.map X = Q.map Y := by
  have : IsGaussian (P.map (matrixRealCoordinatesCLM N ∘ X)) := hX.isGaussian_realCoordinates
  have : IsGaussian (Q.map (matrixRealCoordinatesCLM N ∘ Y)) := hY.isGaussian_realCoordinates
  have hcoords : P.map (matrixRealCoordinatesCLM N ∘ X) =
      Q.map (matrixRealCoordinatesCLM N ∘ Y) :=
    IsGaussian.ext (hX.integral_realCoordinates.trans hY.integral_realCoordinates.symm)
      (hX.covarianceBilin_realCoordinates_eq hY)
  have hback := congrArg (Measure.map (matrixFromRealCoordinates N)) hcoords
  rw [Measure.map_map (measurable_matrixFromRealCoordinates N)
      ((matrixRealCoordinatesCLM N).continuous.measurable.comp hX.measurable),
    Measure.map_map (measurable_matrixFromRealCoordinates N)
      ((matrixRealCoordinatesCLM N).continuous.measurable.comp hY.measurable)] at hback
  simpa only [Function.comp_def, matrixFromRealCoordinates_toCoordinates] using hback

end HeatFlow
