module

public import HeatFlow.GaussianComplexDirectionalStein
public import HeatFlow.GaussianLipschitzConcentration
public import HeatFlow.HermitianResolvent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory OV.MatrixModel
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace HeatFlow

local notation "Coordinates(" N ")" => EuclideanSpace ℂ (Fin (N : ℕ) × Fin (N : ℕ))

/-- The real-linear operation `M ↦ M + M*` in the operator norm. -/
def addStarRealCLM (N : Size) : Mat N →L[ℝ] Mat N where
  toFun M := M + star M
  map_add' M K := by simp only [star_add]; abel
  map_smul' r M := by rw [star_smul, star_trivial, smul_add]; rfl
  cont := continuous_id.add continuous_star

/-- The real linear map from the standard Gaussian coordinates to the
Hermitian noise with entry variance `s/N`. -/
def gueNoiseCoordinatesCLM (N : Size) (s : ℝ) : Coordinates(N) →L[ℝ] Mat N :=
  (matrixComplexSMulRealCLM N ((Real.sqrt (s / (N : ℝ)) : ℂ) * (2 : ℂ)⁻¹)).comp
    ((addStarRealCLM N).comp (ovMatrixOfVectorRealCLM N))

@[simp] theorem gueNoiseCoordinatesCLM_apply (N : Size) (s : ℝ) (x : Coordinates(N)) :
    gueNoiseCoordinatesCLM N s x = finiteGUE N s (hermitianPart (matrixOfVector x)) := by
  change ((Real.sqrt (s / (N : ℝ)) : ℂ) * (2 : ℂ)⁻¹) •
      (matrixOfVector x + star (matrixOfVector x)) = _
  rw [← smul_smul]
  rfl

/-- The deformed resolvent on the standard Gaussian coordinates of the pinned
OV law. -/
def deformedGUEResolventCoordinates (N : Size) (A : Hermitian (N : ℕ)) (s : ℝ)
    (z : ℂ) (x : Coordinates(N)) : Mat N :=
  matrixResolvent N z (A.val + gueNoiseCoordinatesCLM N s x)

private theorem isHermitian_coordinateDeformation (N : Size) (A : Hermitian (N : ℕ))
    (s : ℝ) (x : Coordinates(N)) : (A.val + gueNoiseCoordinatesCLM N s x).IsHermitian := by
  rw [gueNoiseCoordinatesCLM_apply]
  exact (deformedFiniteGUE N A s (hermitianPart (matrixOfVector x))).property

/-- The real derivative of the finite deformed-GUE resolvent in the standard
Gaussian coordinates. -/
theorem hasFDerivAt_deformedGUEResolventCoordinates (N : Size)
    (A : Hermitian (N : ℕ)) (s : ℝ) (z : ℂ) (hz : 0 < z.im) (x : Coordinates(N)) :
    HasFDerivAt (deformedGUEResolventCoordinates N A s z)
      (((ContinuousLinearMap.mulLeftRight ℂ (Mat N)
        (deformedGUEResolventCoordinates N A s z x)
        (deformedGUEResolventCoordinates N A s z x)).restrictScalars ℝ).comp
          (gueNoiseCoordinatesCLM N s)) x := by
  have h := hasFDerivAt_matrixResolvent N z _ (isHermitian_coordinateDeformation N A s x) hz
  exact (h.restrictScalars ℝ).comp x ((gueNoiseCoordinatesCLM N s).hasFDerivAt.const_add A.val)

/-- The deformed resolvent's Euclidean operator norm on every Gaussian
coordinate point is bounded by the reciprocal spectral height. -/
theorem norm_deformedGUEResolventCoordinates_le (N : Size) (A : Hermitian (N : ℕ))
    (s : ℝ) (z : ℂ) (hz : 0 < z.im) (x : Coordinates(N)) :
    ‖deformedGUEResolventCoordinates N A s z x‖ ≤ z.im⁻¹ := by
  simpa only [deformedGUEResolventCoordinates, operatorNorm, Matrix.l2_opNorm_toEuclideanCLM] using
    operatorNorm_matrixResolvent_le N _ (isHermitian_coordinateDeformation N A s x) z hz

private def matrixEntryCLM (N : Size) (i j : Fin (N : ℕ)) : Mat N →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap

private def gueRealEntryDirection (N : Size) (i j : Fin (N : ℕ)) : Coordinates(N) :=
  (2 : ℝ)⁻¹ • (EuclideanSpace.single (j, i) 1 + EuclideanSpace.single (i, j) 1)

private def gueImagEntryDirection (N : Size) (i j : Fin (N : ℕ)) : Coordinates(N) :=
  (2 : ℝ)⁻¹ • (EuclideanSpace.single (j, i) Complex.I - EuclideanSpace.single (i, j) Complex.I)

private theorem inner_single_one_coordinates (N : Size) (q : Fin (N : ℕ) × Fin (N : ℕ))
    (x : Coordinates(N)) : ⟪EuclideanSpace.single q (1 : ℂ), x⟫_ℝ = (x q).re := by
  simp [PiLp.inner_apply, PiLp.single_apply, Complex.inner, apply_ite]

private theorem inner_single_I_coordinates (N : Size) (q : Fin (N : ℕ) × Fin (N : ℕ))
    (x : Coordinates(N)) : ⟪EuclideanSpace.single q Complex.I, x⟫_ℝ = (x q).im := by
  simp [PiLp.inner_apply, PiLp.single_apply, Complex.inner, apply_ite, Complex.conj_I, mul_comm]

private theorem gueNoise_entry_eq_inner (N : Size) (s : ℝ) (i j : Fin (N : ℕ))
    (x : Coordinates(N)) : gueNoiseCoordinatesCLM N s x i j =
      (Real.sqrt (s / (N : ℝ)) : ℂ) *
        ((⟪gueRealEntryDirection N i j, x⟫_ℝ : ℂ) + Complex.I * ⟪gueImagEntryDirection N i j, x⟫_ℝ) := by
  rw [gueNoiseCoordinatesCLM_apply, finiteGUE]
  congr 1
  change (2 : ℂ)⁻¹ * (x (j, i) + star (x (i, j))) = _
  simp only [gueRealEntryDirection, gueImagEntryDirection, real_inner_smul_left, inner_add_left,
    inner_sub_left, inner_single_one_coordinates, inner_single_I_coordinates]
  apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.star_def]; ring

private theorem gueNoise_entry_directions (N : Size) (s : ℝ) (i j : Fin (N : ℕ)) :
    gueNoiseCoordinatesCLM N s (gueRealEntryDirection N i j) +
      Complex.I • gueNoiseCoordinatesCLM N s (gueImagEntryDirection N i j) =
        (Real.sqrt (s / (N : ℝ)) : ℂ) • Matrix.single j i 1 := by
  ext k l
  change (Real.sqrt (s / (N : ℝ)) : ℂ) * (2 : ℂ)⁻¹ *
      (gueRealEntryDirection N i j (l,k) + star (gueRealEntryDirection N i j (k,l))) +
      Complex.I * ((Real.sqrt (s / (N : ℝ)) : ℂ) * (2 : ℂ)⁻¹ *
        (gueImagEntryDirection N i j (l,k) + star (gueImagEntryDirection N i j (k,l)))) = _
  simp only [gueRealEntryDirection, gueImagEntryDirection, PiLp.smul_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.single_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    Prod.mk.injEq, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [eq_comm (a := k) (b := i), eq_comm (a := k) (b := j),
    eq_comm (a := l) (b := i), eq_comm (a := l) (b := j), and_comm (a := j = l) (b := i = k),
    and_comm (a := i = l) (b := j = k)]
  generalize (Real.sqrt (s / (N : ℝ)) : ℂ) = c
  by_cases h₁ : i = k ∧ j = l <;> by_cases h₂ : j = k ∧ i = l <;>
    simp (disch := assumption) only [ite_eq_left, ite_eq_right, Complex.star_def, map_add, map_sub,
      map_mul, map_inv₀, map_ofNat, map_zero, map_one, Complex.conj_I] <;>
    ring_nf <;> simp [Complex.I_sq]
  ring

/-- Exact entrywise integration by parts for the finite deformed resolvent.
The diagonal and off-diagonal coefficients use the same factor `s/N`. -/
theorem integral_gueNoise_mul_resolvent_entry (N : Size) (A : Hermitian (N : ℕ))
    (s : ℝ) (hs : 0 ≤ s) (z : ℂ) (hz : 0 < z.im) (i j k l : Fin (N : ℕ)) :
    (∫ x, gueNoiseCoordinatesCLM N s x i j * deformedGUEResolventCoordinates N A s z x k l
      ∂stdGaussian (Coordinates(N))) =
      ((s : ℂ) / (N : ℂ)) * ∫ x, deformedGUEResolventCoordinates N A s z x k j *
        deformedGUEResolventCoordinates N A s z x i l ∂stdGaussian (Coordinates(N)) := by
  let G := deformedGUEResolventCoordinates N A s z
  let e := matrixEntryCLM N k l
  let B := gueNoiseCoordinatesCLM N s
  let c : ℂ := Real.sqrt (s / (N : ℝ))
  let d := z.im⁻¹
  let D (x : Coordinates(N)) := e.comp
    (((ContinuousLinearMap.mulLeftRight ℂ (Mat N) (G x) (G x)).restrictScalars ℝ).comp B)
  let C := ‖e‖ * d + ‖e‖ * (d * ‖B‖ * d)
  have hd0 : 0 ≤ d := inv_nonneg.mpr hz.le
  have hG (x : Coordinates(N)) : ‖G x‖ ≤ d :=
    norm_deformedGUEResolventCoordinates_le N A s z hz x
  have hd (x : Coordinates(N)) : HasFDerivAt (fun y => G y k l) (D x) x :=
    e.hasFDerivAt.comp x (hasFDerivAt_deformedGUEResolventCoordinates N A s z hz x)
  have hf (x : Coordinates(N)) : ‖G x k l‖ ≤ C := by
    change ‖e (G x)‖ ≤ C
    exact (e.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hG x) (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity)))
  have hD (x : Coordinates(N)) : ‖D x‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp [C]; positivity)
    intro v
    change ‖e (G x * (B v) * G x)‖ ≤ C * ‖v‖
    calc
      _ ≤ ‖e‖ * ‖G x * B v * G x‖ := e.le_opNorm _
      _ ≤ ‖e‖ * (d * (‖B‖ * ‖v‖) * d) := by
        gcongr
        exact ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans (by
          gcongr
          · exact hG x
          · exact B.le_opNorm v
          · exact hG x)
      _ = (‖e‖ * (d * ‖B‖ * d)) * ‖v‖ := by ring
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) hd0)) (norm_nonneg _)
  have hcomb (x : Coordinates(N)) :
      D x (gueRealEntryDirection N i j) + Complex.I * D x (gueImagEntryDirection N i j) =
        c * (G x k j * G x i l) := by
    have h := congrArg (fun M : Mat N => (G x * M * G x) k l)
      (gueNoise_entry_directions N s i j)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
    change (G x * B (gueRealEntryDirection N i j) * G x) k l +
      Complex.I * (G x * B (gueImagEntryDirection N i j) * G x) k l = _
    rw [h]
    congr 1
    rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.mul_single_apply_same, mul_one]
    · intro r _ hr
      rw [Matrix.mul_single_apply_of_ne (1 : ℂ) j i k r hr (G x), zero_mul]
    · exact fun hi => (hi (Finset.mem_univ i)).elim
  have hstein := integral_linearCombination_fderiv_apply_stdGaussian_complex
    (fun x => G x k l) D hd C (by dsimp [C]; positivity) hf hD
    (gueRealEntryDirection N i j) (gueImagEntryDirection N i j) Complex.I
  have hc : c * c = (s : ℂ) / (N : ℂ) := by
    have hsN : 0 ≤ s / (N : ℝ) := div_nonneg hs (Nat.cast_nonneg _)
    change ((Real.sqrt (s / (N : ℝ)) : ℂ) * (Real.sqrt (s / (N : ℝ)) : ℂ)) = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsN, Complex.ofReal_div, Complex.ofReal_natCast]
  change (∫ x, B x i j * G x k l ∂stdGaussian (Coordinates(N))) = _
  simp_rw [show ∀ x, B x i j = c * _ from gueNoise_entry_eq_inner N s i j, mul_assoc]
  rw [integral_const_mul, ← hstein]
  simp_rw [hcomb, integral_const_mul, ← mul_assoc, hc]
  rfl

private theorem continuous_deformedGUEResolventCoordinates (N : Size)
    (A : Hermitian (N : ℕ)) (s : ℝ) (z : ℂ) (hz : 0 < z.im) :
    Continuous (deformedGUEResolventCoordinates N A s z) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hasFDerivAt_deformedGUEResolventCoordinates N A s z hz x).continuousAt

/-- The actual matrix-valued resolvent on the standard Gaussian coordinates is
Bochner integrable in the Euclidean operator norm. -/
theorem integrable_deformedGUEResolventCoordinates (N : Size)
    (A : Hermitian (N : ℕ)) (s : ℝ) (z : ℂ) (hz : 0 < z.im) :
    Integrable (deformedGUEResolventCoordinates N A s z) (stdGaussian (Coordinates(N))) :=
  (integrable_const (z.im⁻¹ : ℝ)).mono'
    (continuous_deformedGUEResolventCoordinates N A s z hz).aestronglyMeasurable
    (ae_of_all _ (norm_deformedGUEResolventCoordinates_le N A s z hz))

private def matrixTraceCLM (N : Size) : Mat N →L[ℝ] ℂ :=
  (Matrix.traceLinearMap (Fin (N : ℕ)) ℝ ℂ).toContinuousLinearMap

/-- The exact averaged finite deformed-GUE matrix resolvent identity in the
normalized standard Gaussian coordinates, with `G` the actual resolvent. -/
theorem deformedGUEResolventCoordinates_stein (N : Size)
    (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s) (z : ℂ) (hz : 0 < z.im) :
    let G := deformedGUEResolventCoordinates N A s z
    (algebraMap ℂ (Mat N) z - A.val) * (∫ x, G x ∂stdGaussian (Coordinates(N))) =
      1 + (s : ℂ) • ∫ x, (Matrix.trace (G x) / (N : ℂ)) • G x
        ∂stdGaussian (Coordinates(N)) := by
  dsimp only
  let G := deformedGUEResolventCoordinates N A s z
  let B := gueNoiseCoordinatesCLM N s
  let L := algebraMap ℂ (Mat N) z - A.val
  let γ := stdGaussian (Coordinates(N))
  let T := matrixTraceCLM N
  have hG := integrable_deformedGUEResolventCoordinates N A s z hz
  have hcG := continuous_deformedGUEResolventCoordinates N A s z hz
  have hB : Integrable (fun x => B x * G x) γ := by
    refine ((IsGaussian.integrable_id (μ := γ)).norm.const_mul (‖B‖ * z.im⁻¹)).mono'
      (B.continuous.mul hcG).aestronglyMeasurable ?_
    filter_upwards with x
    calc
      _ ≤ ‖B x‖ * ‖G x‖ := norm_mul_le _ _
      _ ≤ (‖B‖ * ‖x‖) * z.im⁻¹ := mul_le_mul (B.le_opNorm _)
        (norm_deformedGUEResolventCoordinates_le N A s z hz x) (norm_nonneg _) (by positivity)
      _ = _ := by simp only [id_eq]; ring
  have hT : Integrable (fun x => Matrix.trace (G x) • G x) γ := by
    change Integrable (fun x => T (G x) • G x) γ
    refine (integrable_const (‖T‖ * z.im⁻¹ * z.im⁻¹)).mono'
      ((T.continuous.comp hcG).smul hcG).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_smul]
    have hx := norm_deformedGUEResolventCoordinates_le N A s z hz x
    exact mul_le_mul ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
      hx (norm_nonneg _) (by positivity)
  have hContract : (∫ x, B x * G x ∂γ) = ((s : ℂ) / (N : ℂ)) •
        ∫ x, Matrix.trace (G x) • G x ∂γ := by
    ext i j
    let e := matrixEntryCLM N i j
    change e (∫ x, B x * G x ∂γ) = _
    rw [← e.integral_comp_comm hB, Matrix.smul_apply, ← show e (∫ x, Matrix.trace (G x) • G x ∂γ) =
      (∫ x, Matrix.trace (G x) • G x ∂γ) i j from rfl, ← e.integral_comp_comm hT]
    change (∫ x, (B x * G x) i j ∂γ) = ((s : ℂ) / (N : ℂ)) *
      ∫ x, Matrix.trace (G x) * G x i j ∂γ
    have eInt (k l : Fin (N : ℕ)) : Integrable (fun x => G x k l) γ :=
      (matrixEntryCLM N k l).integrable_comp hG
    have hbd (k l : Fin (N : ℕ)) (x : Coordinates(N)) : ‖G x k l‖ ≤
        ‖matrixEntryCLM N k l‖ * z.im⁻¹ :=
      ((matrixEntryCLM N k l).le_opNorm (G x)).trans (mul_le_mul_of_nonneg_left
        (norm_deformedGUEResolventCoordinates_le N A s z hz x) (norm_nonneg _))
    have hsumL (k : Fin (N : ℕ)) : Integrable (fun x => B x i k * G x k j) γ :=
      ((matrixEntryCLM N i k).integrable_comp (B.integrable_comp (IsGaussian.integrable_id (μ := γ)))).mul_bdd
        (eInt k j).aestronglyMeasurable (ae_of_all _ (hbd k j))
    have hsumR (k : Fin (N : ℕ)) : Integrable (fun x => G x k k * G x i j) γ :=
      (eInt k k).mul_bdd (eInt i j).aestronglyMeasurable (ae_of_all _ (hbd i j))
    simp_rw [Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
    rw [integral_finsetSum _ (fun k _ => hsumL k), integral_finsetSum _ (fun k _ => hsumR k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => integral_gueNoise_mul_resolvent_entry N A s hs z hz i k k j
  have hLG (x : Coordinates(N)) : L * G x = 1 + B x * G x := by
    have hu := isUnit_shift_of_isHermitian N (A.val + B x)
      (isHermitian_coordinateDeformation N A s x) z hz
    have hg : (L - B x) * G x = 1 := by
      have he : L - B x = algebraMap ℂ (Mat N) z - (A.val + B x) := (sub_add_eq_sub_sub _ _ _).symm
      rw [he]
      exact Ring.mul_inverse_cancel _ hu
    rw [sub_mul] at hg
    exact eq_add_of_sub_eq hg
  let leftMul := ContinuousLinearMap.mulLeftRight ℂ (Mat N) L 1
  change L * (∫ x, G x ∂γ) = 1 + (s : ℂ) •
    ∫ x, (Matrix.trace (G x) / (N : ℂ)) • G x ∂γ
  have hIntegral : L * (∫ x, G x ∂γ) = ∫ x, L * G x ∂γ := by
    simpa only [leftMul, ContinuousLinearMap.mulLeftRight_apply, mul_one] using
      (leftMul.integral_comp_comm hG).symm
  rw [hIntegral]
  simp_rw [hLG]
  rw [integral_add (integrable_const _) hB, integral_const, probReal_univ, one_smul, hContract]
  have hnorm (x : Coordinates(N)) : (Matrix.trace (G x) / (N : ℂ)) • G x =
      (N : ℂ)⁻¹ • (Matrix.trace (G x) • G x) := by
    rw [smul_smul, div_eq_mul_inv, mul_comm]
  simp_rw [hnorm]
  rw [integral_smul, smul_smul, div_eq_mul_inv]

/-- The resolvent of the actual deformed finite GUE varies continuously on
the Hermitian sample space at each upper-half-plane parameter. -/
theorem continuous_matrixResolvent_deformedFiniteGUE (N : Size)
    (A : Hermitian (N : ℕ)) (s : ℝ) (z : ℂ) (hz : 0 < z.im) :
    Continuous (fun H : Hermitian (N : ℕ) => matrixResolvent N z (A.val + finiteGUE N s H)) := by
  apply continuous_iff_continuousAt.mpr
  intro H
  let B (K : Hermitian (N : ℕ)) : Mat N := (deformedFiniteGUE N A s K).val
  have hB : Continuous B := continuous_subtype_val.comp (continuous_deformedFiniteGUE N A s)
  change ContinuousAt (matrixResolvent N z ∘ B) H
  exact ((hasFDerivAt_matrixResolvent N z (B H) (deformedFiniteGUE N A s H).property hz).continuousAt).comp
    (hB.continuousAt (x := H))

/-- The finite Stein resolvent equation on the literal pinned Hermitian GUE
law, including the factor `s` multiplying the normalized trace product. -/
theorem deformedFiniteGUEResolvent_stein (N : Size)
    (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s) (z : ℂ) (hz : 0 < z.im) :
    let G (H : Hermitian (N : ℕ)) := matrixResolvent N z (A.val + finiteGUE N s H)
    (algebraMap ℂ (Mat N) z - A.val) * (∫ H, G H ∂gaussianHermitianLaw (N : ℕ)) =
      1 + (s : ℂ) • ∫ H, (Matrix.trace (G H) / (N : ℂ)) • G H ∂gaussianHermitianLaw (N : ℕ) := by
  dsimp only
  let q (x : Coordinates(N)) := hermitianPart (matrixOfVector x)
  let G (H : Hermitian (N : ℕ)) := matrixResolvent N z (A.val + finiteGUE N s H)
  have hq : Measurable q := (measurable_hermitianPart _).comp (measurable_matrixOfVector _)
  have hG : Continuous G := continuous_matrixResolvent_deformedFiniteGUE N A s z hz
  have hTrace : Continuous (fun H => Matrix.trace (G H) / (N : ℂ)) :=
    ((matrixTraceCLM N).continuous.comp hG).div_const _
  have hProduct : Continuous (fun H => (Matrix.trace (G H) / (N : ℂ)) • G H) := hTrace.smul hG
  change (algebraMap ℂ (Mat N) z - A.val) * (∫ H, G H ∂gaussianHermitianLaw (N : ℕ)) =
    1 + (s : ℂ) • ∫ H, (Matrix.trace (G H) / (N : ℂ)) • G H ∂gaussianHermitianLaw (N : ℕ)
  rw [gaussianHermitianLaw_eq_map_stdGaussian, integral_map hq.aemeasurable hG.aestronglyMeasurable,
    integral_map hq.aemeasurable hProduct.aestronglyMeasurable]
  have he (x : Coordinates(N)) : G (q x) = deformedGUEResolventCoordinates N A s z x := by
    simp [q, G, deformedGUEResolventCoordinates]
  simp_rw [he]
  exact deformedGUEResolventCoordinates_stein N A s hs z hz

end HeatFlow
