module

public import HeatFlow.GaussianAffine
public import HeatFlow.GaussianUniqueness
public import HeatFlow.GaussianParameters
public import HeatFlow.GaussianPolynomialMoments
public import OV.GaussianHermitianCoordinates

import Mathlib.Tactic.Ring

/-! Exact finite GUE normalization from the pinned OV Gaussian Hermitian construction.
The OV law has diagonal variance one and off-diagonal complex variance one.
The paper's law therefore scales its matrices by `sqrt (s / N)`. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open OV.MatrixModel
open scoped ENNReal NNReal

namespace HeatFlow

/-- The real-isotropic standard complex Gaussian has total complex variance two. -/
theorem circularGaussian_two_eq_stdGaussian : circularGaussian 2 = stdGaussian ℂ := by
  rw [circularGaussian, standardComplexGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have hf : (fun z : ℂ => Real.sqrt (2 : ℝ≥0) • z) ∘
      (fun z : ℂ => (Real.sqrt 2)⁻¹ • z) = id := by
    funext z
    simp only [NNReal.coe_ofNat, Function.comp_apply, smul_smul]
    rw [mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]
    rfl
  rw [hf, Measure.map_id]

theorem integral_stdGaussian_complex_mul_star :
    (∫ z : ℂ, z * star z ∂stdGaussian ℂ) = 2 := by
  rw [← circularGaussian_two_eq_stdGaussian]
  simpa using integral_circularGaussian_monomial 2 1 1

theorem integral_stdGaussian_complex_mul_self :
    (∫ z : ℂ, z * z ∂stdGaussian ℂ) = 0 := by
  rw [← circularGaussian_two_eq_stdGaussian]
  simpa only [pow_two] using integral_circularGaussian_sq 2

/-- OV's vector-to-matrix map is real continuous linear. -/
def ovMatrixOfVectorRealCLM (N : Size) :
    EuclideanSpace ℂ (Fin (N : ℕ) × Fin (N : ℕ)) →L[ℝ] Mat N where
  toFun := matrixOfVector
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  cont := continuous_matrix fun i j => PiLp.continuous_apply 2 _ (j, i)

@[simp] theorem ovMatrixOfVectorRealCLM_apply (N : Size)
    (v : EuclideanSpace ℂ (Fin (N : ℕ) × Fin (N : ℕ))) :
    ovMatrixOfVectorRealCLM N v = matrixOfVector v := rfl

/-- The full raw OV matrix law is jointly real Gaussian. -/
theorem isGaussian_isotropicGaussianMatrixLaw (N : Size) :
    IsGaussian (isotropicGaussianMatrixLaw (N : ℕ)) := by
  change IsGaussian ((stdGaussian (EuclideanSpace ℂ (Fin (N : ℕ) × Fin (N : ℕ)))).map
    (ovMatrixOfVectorRealCLM N))
  exact isGaussian_map_of_measurable (ovMatrixOfVectorRealCLM N).continuous.measurable

theorem isotropicGaussianMatrixLaw_integral_entry (N : Size) (i j : Fin (N : ℕ)) :
    (∫ A, A i j ∂isotropicGaussianMatrixLaw (N : ℕ)) = 0 := by
  have h := integral_id_stdGaussian (E := ℂ)
  rw [← isotropicGaussianMatrixLaw_entry i j,
    integral_map (measurable_matrixEntry i j).aemeasurable (by fun_prop)] at h
  exact h

theorem isotropicGaussianMatrixLaw_memLp_entry (N : Size) (i j : Fin (N : ℕ)) :
    MemLp (fun A => A i j) 2 (isotropicGaussianMatrixLaw (N : ℕ)) := by
  have h : MemLp id 2 ((isotropicGaussianMatrixLaw (N : ℕ)).map (fun A => A i j)) := by
    rw [isotropicGaussianMatrixLaw_entry]
    exact IsGaussian.memLp_two_id
  exact h.comp_of_map (measurable_matrixEntry i j).aemeasurable

/-- Raw ordered entries have zero unconjugated second moments. -/
theorem isotropicGaussianMatrixLaw_integral_entry_mul (N : Size) (i j k l : Fin (N : ℕ)) :
    (∫ A, A i j * A k l ∂isotropicGaussianMatrixLaw (N : ℕ)) = 0 := by
  by_cases h : (j, i) = (l, k)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have he := integral_stdGaussian_complex_mul_self
    rw [← isotropicGaussianMatrixLaw_entry i j,
      integral_map (measurable_matrixEntry i j).aemeasurable (by fun_prop)] at he
    exact he
  · have hind := (isotropicGaussianMatrixLaw_entries_independent (N : ℕ)).indepFun h
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_matrixEntry i j).aestronglyMeasurable
      (measurable_matrixEntry k l).aestronglyMeasurable,
      isotropicGaussianMatrixLaw_integral_entry, zero_mul]

/-- Raw ordered entries have conjugated covariance `2δᵢₖδⱼₗ`. -/
theorem isotropicGaussianMatrixLaw_integral_entry_mul_star (N : Size)
    (i j k l : Fin (N : ℕ)) :
    (∫ A, A i j * star (A k l) ∂isotropicGaussianMatrixLaw (N : ℕ)) =
      2 * (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
  by_cases h : (j, i) = (l, k)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have he := integral_stdGaussian_complex_mul_star
    rw [← isotropicGaussianMatrixLaw_entry i j,
      integral_map (measurable_matrixEntry i j).aemeasurable (by fun_prop)] at he
    simpa using he
  · have hind : IndepFun (fun A : Mat N => A i j) (fun A : Mat N => star (A k l))
        (isotropicGaussianMatrixLaw (N : ℕ)) :=
      ((isotropicGaussianMatrixLaw_entries_independent (N : ℕ)).indepFun h).comp
        measurable_id Complex.continuous_conj.measurable
    have he : (∫ A, A i j * star (A k l) ∂isotropicGaussianMatrixLaw (N : ℕ)) = 0 := by
      rw [hind.integral_fun_mul_eq_mul_integral
        (measurable_matrixEntry i j).aestronglyMeasurable
        (Complex.continuous_conj.measurable.comp (measurable_matrixEntry k l)).aestronglyMeasurable,
        isotropicGaussianMatrixLaw_integral_entry, zero_mul]
    rw [he]
    by_cases hi : i = k <;> by_cases hj : j = l <;> simp_all

private theorem integral_complex_star {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℂ) :
    (∫ ω, star (f ω) ∂P) = star (∫ ω, f ω ∂P) :=
  Complex.conjLIE.toLinearIsometry.integral_comp_comm f

theorem isotropicGaussianMatrixLaw_integral_star_entry_mul (N : Size)
    (i j k l : Fin (N : ℕ)) :
    (∫ A, star (A i j) * A k l ∂isotropicGaussianMatrixLaw (N : ℕ)) =
      2 * (if k = i then 1 else 0) * (if l = j then 1 else 0) := by
  have hf : (fun A : Mat N => star (A i j) * A k l) =
      (fun A : Mat N => A k l * star (A i j)) := by
    funext A
    exact mul_comm _ _
  rw [hf]
  exact isotropicGaussianMatrixLaw_integral_entry_mul_star N k l i j

theorem isotropicGaussianMatrixLaw_integral_star_entry_mul_star (N : Size)
    (i j k l : Fin (N : ℕ)) :
    (∫ A, star (A i j) * star (A k l) ∂isotropicGaussianMatrixLaw (N : ℕ)) = 0 := by
  have hf : (fun A : Mat N => star (A i j) * star (A k l)) =
      (fun A : Mat N => star (A i j * A k l)) := by
    funext A
    simp only [star_mul]
    exact mul_comm _ _
  rw [hf, integral_complex_star, isotropicGaussianMatrixLaw_integral_entry_mul, star_zero]

/-- Taking the Hermitian part is real continuous linear on the matrix product topology. -/
def ovHermitianPartRealCLM (N : Size) : Mat N →L[ℝ] Mat N where
  toFun A := (hermitianPart A).val
  map_add' A B := by
    ext i j
    simp [hermitianPart, Matrix.star_apply]
    ring
  map_smul' r A := by
    ext i j
    simp [hermitianPart, Matrix.star_apply, Complex.real_smul]
    ring
  cont := by
    change Continuous (fun A : Mat N => (2 : ℂ)⁻¹ • (A + star A))
    fun_prop

@[simp] theorem ovHermitianPartRealCLM_apply (N : Size) (A : Mat N) :
    ovHermitianPartRealCLM N A = (hermitianPart A).val := rfl

theorem ovHermitianPart_entry (N : Size) (A : Mat N) (i j : Fin (N : ℕ)) :
    (hermitianPart A).val i j = (2 : ℂ)⁻¹ * (A i j + star (A j i)) := by
  rfl

/-- The entire OV Hermitian matrix, rather than only its individual entries, is real Gaussian. -/
theorem isGaussian_gaussianHermitianLaw_val (N : Size) :
    IsGaussian ((gaussianHermitianLaw (N : ℕ)).map (fun H => H.val)) := by
  rw [gaussianHermitianLaw,
    Measure.map_map measurable_subtype_coe (measurable_hermitianPart (N : ℕ)),
    isotropicGaussianMatrixLaw,
    Measure.map_map (measurable_subtype_coe.comp (measurable_hermitianPart (N : ℕ)))
      (measurable_matrixOfVector (N : ℕ))]
  change IsGaussian ((stdGaussian (EuclideanSpace ℂ (Fin (N : ℕ) × Fin (N : ℕ)))).map
    ((ovHermitianPartRealCLM N).comp (ovMatrixOfVectorRealCLM N)))
  exact isGaussian_map_of_measurable
    ((ovHermitianPartRealCLM N).comp (ovMatrixOfVectorRealCLM N)).continuous.measurable

theorem gaussianHermitianLaw_integral_entry (N : Size) (i j : Fin (N : ℕ)) :
    (∫ H, H.val i j ∂gaussianHermitianLaw (N : ℕ)) = 0 := by
  rw [gaussianHermitianLaw, integral_map (μ := isotropicGaussianMatrixLaw (N : ℕ))
    (f := fun H : Hermitian (N : ℕ) => H.val i j)
    (measurable_hermitianPart (N : ℕ)).aemeasurable
    ((measurable_matrixEntry i j).comp measurable_subtype_coe).aestronglyMeasurable]
  simp only [ovHermitianPart_entry N]
  have hi := (isotropicGaussianMatrixLaw_memLp_entry N i j).integrable (by simp)
  have hj := (isotropicGaussianMatrixLaw_memLp_entry N j i).star.integrable (by simp)
  rw [integral_const_mul,
    integral_add (f := fun A : Mat N => A i j) (g := fun A : Mat N => star (A j i)) hi hj,
    integral_complex_star, isotropicGaussianMatrixLaw_integral_entry,
    isotropicGaussianMatrixLaw_integral_entry, star_zero, add_zero, mul_zero]

private theorem integral_two_sums_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f g a b : Ω → ℂ)
    (hfa : Integrable (f * a) P) (hga : Integrable (g * a) P)
    (hfb : Integrable (f * b) P) (hgb : Integrable (g * b) P) :
    (∫ ω, (f ω + g ω) * (a ω + b ω) ∂P) =
      ((∫ ω, f ω * a ω ∂P) + ∫ ω, g ω * a ω ∂P) +
        ((∫ ω, f ω * b ω ∂P) + ∫ ω, g ω * b ω ∂P) := by
  simp only [add_mul, mul_add]
  rw [integral_add
    (f := fun ω => f ω * a ω + g ω * a ω)
    (g := fun ω => f ω * b ω + g ω * b ω) (hfa.add hga) (hfb.add hgb),
    integral_add (f := fun ω => f ω * a ω) (g := fun ω => g ω * a ω) hfa hga,
    integral_add (f := fun ω => f ω * b ω) (g := fun ω => g ω * b ω) hfb hgb]

/-- Every pair of entries of the OV Hermitian matrix has the GUE unconjugated covariance. -/
theorem gaussianHermitianLaw_integral_entry_mul (N : Size) (i j k l : Fin (N : ℕ)) :
    (∫ H, H.val i j * H.val k l ∂gaussianHermitianLaw (N : ℕ)) =
      (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  rw [gaussianHermitianLaw, integral_map (μ := isotropicGaussianMatrixLaw (N : ℕ))
    (f := fun H : Hermitian (N : ℕ) => H.val i j * H.val k l)
    (measurable_hermitianPart (N : ℕ)).aemeasurable
    (((measurable_matrixEntry i j).comp measurable_subtype_coe).mul
      ((measurable_matrixEntry k l).comp measurable_subtype_coe)).aestronglyMeasurable]
  have hf : (fun A : Mat N => (hermitianPart A).val i j * (hermitianPart A).val k l) =
      (fun A : Mat N => ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) *
        ((A i j + star (A j i)) * (A k l + star (A l k)))) := by
    funext A
    simp only [ovHermitianPart_entry N]
    ring
  rw [hf, integral_const_mul]
  have hfa := (isotropicGaussianMatrixLaw_memLp_entry N i j).integrable_mul
    (isotropicGaussianMatrixLaw_memLp_entry N k l)
  have hga := (isotropicGaussianMatrixLaw_memLp_entry N j i).star.integrable_mul
    (isotropicGaussianMatrixLaw_memLp_entry N k l)
  have hfb := (isotropicGaussianMatrixLaw_memLp_entry N i j).integrable_mul
    (isotropicGaussianMatrixLaw_memLp_entry N l k).star
  have hgb := (isotropicGaussianMatrixLaw_memLp_entry N j i).star.integrable_mul
    (isotropicGaussianMatrixLaw_memLp_entry N l k).star
  rw [integral_two_sums_mul (isotropicGaussianMatrixLaw (N : ℕ))
      (fun A : Mat N => A i j) (fun A : Mat N => star (A j i))
      (fun A : Mat N => A k l) (fun A : Mat N => star (A l k)) hfa hga hfb hgb,
    isotropicGaussianMatrixLaw_integral_entry_mul,
    isotropicGaussianMatrixLaw_integral_star_entry_mul,
    isotropicGaussianMatrixLaw_integral_entry_mul_star,
    isotropicGaussianMatrixLaw_integral_star_entry_mul_star]
  by_cases hi : i = l <;> by_cases hj : j = k <;> norm_num [hi, hj, eq_comm]

/-- Every pair of entries of the OV Hermitian matrix has the GUE conjugated covariance. -/
theorem gaussianHermitianLaw_integral_entry_mul_star (N : Size)
    (i j k l : Fin (N : ℕ)) :
    (∫ H, H.val i j * star (H.val k l) ∂gaussianHermitianLaw (N : ℕ)) =
      (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
  have hf : (fun H : Hermitian (N : ℕ) => H.val i j * star (H.val k l)) =
      (fun H : Hermitian (N : ℕ) => H.val i j * H.val l k) := by
    funext H
    rw [H.property.apply l k]
  rw [hf]
  exact gaussianHermitianLaw_integral_entry_mul N i j l k

/-- The unscaled OV GUE law is an elliptic Gaussian with `s = c = N`.
This includes its full jointly real Gaussian law and every pair of entry covariances. -/
theorem gaussianHermitianLaw_elliptic (N : Size) :
    EllipticGaussian (gaussianHermitianLaw (N : ℕ)) N ((N : ℕ) : ℝ) ((N : ℕ) : ℂ)
      (fun H => H.val) where
  measurable := measurable_subtype_coe
  jointly_real_gaussian := isGaussian_gaussianHermitianLaw_val N
  centered i j := gaussianHermitianLaw_integral_entry N i j
  covariance i j k l := by
    rw [gaussianHermitianLaw_integral_entry_mul_star]
    have hn : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.pos.ne'
    simp only [Complex.ofReal_natCast, div_self hn, one_mul]
  pseudocovariance i j k l := by
    rw [gaussianHermitianLaw_integral_entry_mul]
    have hn : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.pos.ne'
    simp only [div_self hn, one_mul]

/-- The finite GUE matrix in the paper's variance convention, constructed from the
pinned OV Hermitian Gaussian law by the real factor `sqrt (s / N)`. -/
def finiteGUE (N : Size) (s : ℝ) (H : Hermitian (N : ℕ)) : Mat N :=
  fun i j => (Real.sqrt (s / ((N : ℕ) : ℝ)) : ℂ) * H.val i j

/-- The finite GUE probability law with the paper's normalization. -/
def finiteGUELaw (N : Size) (s : ℝ) : Measure (Mat N) :=
  (gaussianHermitianLaw (N : ℕ)).map (finiteGUE N s)

theorem measurable_finiteGUE (N : Size) (s : ℝ) : Measurable (finiteGUE N s) := by
  change Measurable (matrixComplexSMulRealCLM N (Real.sqrt (s / ((N : ℕ) : ℝ)) : ℂ) ∘
    (fun H : Hermitian (N : ℕ) => H.val))
  exact (matrixComplexSMulRealCLM N _).continuous.measurable.comp measurable_subtype_coe

instance finiteGUELaw_probability (N : Size) (s : ℝ) : IsProbabilityMeasure (finiteGUELaw N s) := by
  unfold finiteGUELaw
  infer_instance

/-- The canonical finite GUE satisfies every field of the Gaussian matrix law. -/
theorem finiteGUE_elliptic (N : Size) (s : ℝ) (hs : 0 ≤ s) :
    EllipticGaussian (gaussianHermitianLaw (N : ℕ)) N s (s : ℂ) (finiteGUE N s) := by
  have hn : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
  have hr : Real.sqrt (s / ((N : ℕ) : ℝ)) ^ 2 * ((N : ℕ) : ℝ) = s := by
    rw [Real.sq_sqrt (div_nonneg hs hn.le), div_mul_cancel₀ _ hn.ne']
  have hnorm : Complex.normSq (Real.sqrt (s / ((N : ℕ) : ℝ)) : ℂ) * ((N : ℕ) : ℝ) = s := by
    simpa only [Complex.normSq_ofReal, ← pow_two] using hr
  have hcov : (Real.sqrt (s / ((N : ℕ) : ℝ)) : ℂ) ^ 2 * ((N : ℕ) : ℂ) = (s : ℂ) := by
    exact_mod_cast hr
  have h := (gaussianHermitianLaw_elliptic N).smul
    (Real.sqrt (s / ((N : ℕ) : ℝ)) : ℂ)
  rw [hnorm, hcov] at h
  exact h

@[simp] theorem finiteGUELaw_zero (N : Size) : finiteGUELaw N 0 = Measure.dirac 0 := by
  have hf : finiteGUE N 0 = (fun _ : Hermitian (N : ℕ) => (0 : Mat N)) := by
    funext H
    ext i j
    simp [finiteGUE]
  rw [finiteGUELaw, hf, Measure.map_const, measure_univ, one_smul]

/-- Every boundary Gaussian matrix with real covariance `c = s` has the canonical
finite GUE law. Its nonnegative variance is derived from the definition. -/
theorem EllipticGaussian.map_eq_finiteGUELaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size}
    {s : ℝ} {X : Ω → Mat N} (h : EllipticGaussian P N s (s : ℂ) X) :
    P.map X = finiteGUELaw N s :=
  h.map_eq (finiteGUE_elliptic N s h.variance_nonneg)

end HeatFlow
