module

public import HeatFlow.DeformedGUEResolventStein
public import HeatFlow.MeanHermitianResolvent
public import HeatFlow.PasturFixedPoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory OV.MatrixModel
open scoped Matrix.Norms.L2Operator

namespace HeatFlow

local notation "Coordinates(" N ")" => EuclideanSpace ℂ (Fin (N : ℕ) × Fin (N : ℕ))

private theorem matrix_entry_norm_le (N : Size) (M : Mat N) (i j : Fin (N : ℕ)) :
    ‖M i j‖ ≤ ‖M‖ := by
  let T := Matrix.toEuclideanCLM (n := Fin (N : ℕ)) (𝕜 := ℂ) M
  let v : EuclideanSpace ℂ (Fin (N : ℕ)) := EuclideanSpace.single j 1
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hm : (T v) i = M i j := by
    rw [show T v = WithLp.toLp 2 (M.mulVec (Pi.single j 1)) from Matrix.toEuclideanCLM_toLp _ _]
    rw [Matrix.mulVec_single_one]; rfl
  have h₁ : ‖(T v) i‖ ≤ ‖T v‖ := PiLp.norm_apply_le _ _
  rw [hm] at h₁
  simpa only [hv, mul_one, T, Matrix.l2_opNorm_toEuclideanCLM] using h₁.trans (T.le_opNorm v)

/-- The normalized matrix trace is a contraction in the Euclidean operator norm. -/
theorem norm_normalized_matrixTrace_le (N : Size) (M : Mat N) :
    ‖Matrix.trace M / (N : ℂ)‖ ≤ ‖M‖ := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.pos
  rw [norm_div, show ‖(N : ℂ)‖ = (N : ℝ) by
    simp, div_le_iff₀ hN, Matrix.trace]
  calc
    _ ≤ ∑ i : Fin (N : ℕ), ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (N : ℕ), ‖M‖ := Finset.sum_le_sum fun i _ => matrix_entry_norm_le N M i i
    _ = _ := by simp [mul_comm]

private def normalizedMatrixTraceCLM (N : Size) : Mat N →L[ℂ] ℂ :=
  (N : ℂ)⁻¹ • (Matrix.traceLinearMap (Fin (N : ℕ)) ℂ ℂ).toContinuousLinearMap

private theorem normalizedMatrixTraceCLM_apply (N : Size) (M : Mat N) :
    normalizedMatrixTraceCLM N M = Matrix.trace M / (N : ℂ) := by
  change (N : ℂ)⁻¹ * Matrix.trace M = _
  rw [div_eq_mul_inv, mul_comm]

/-- The actual mean eigenvalue law is the normalized trace integrated on the
pinned real-isotropic coordinates. -/
theorem cauchyTransform_meanDeformedGUELaw_eq_coordinateTrace (N : Size)
    (A : Hermitian (N : ℕ)) (s : ℝ) (z : ℂ) (hz : 0 < z.im) :
    cauchyTransform (meanDeformedGUELaw N s A : Measure ℝ) z =
      ∫ x, Matrix.trace (deformedGUEResolventCoordinates N A s z x) / (N : ℂ)
        ∂stdGaussian (Coordinates(N)) := by
  rw [cauchyTransform_meanDeformedGUELaw_eq_trace N s A z hz, gaussianHermitianLaw_eq_map_stdGaussian]
  let q (x : Coordinates(N)) := hermitianPart (matrixOfVector x)
  have hq : Measurable q := (measurable_hermitianPart _).comp (measurable_matrixOfVector _)
  have hc := continuous_matrixResolvent_deformedFiniteGUE N A s z hz
  have hTrace : Continuous (fun H : Hermitian (N : ℕ) =>
      Matrix.trace (matrixResolvent N z (A.val + finiteGUE N s H)) / (N : ℂ)) := by
    simp_rw [← normalizedMatrixTraceCLM_apply]
    exact (normalizedMatrixTraceCLM N).continuous.comp hc
  rw [integral_map hq.aemeasurable hTrace.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [deformedGUEResolventCoordinates, q]

/-- At zero noise, the actual Cauchy transform is the finite deterministic
normalized resolvent trace. -/
theorem cauchyTransform_meanDeformedGUELaw_zero_eq_trace (N : Size)
    (A : Hermitian (N : ℕ)) (z : ℂ) (hz : 0 < z.im) :
    cauchyTransform (meanDeformedGUELaw N 0 A : Measure ℝ) z = Matrix.trace (matrixResolvent N z A.val) / (N : ℂ) := by
  rw [cauchyTransform_meanDeformedGUELaw_eq_trace N 0 A z hz]
  have h (H : Hermitian (N : ℕ)) : finiteGUE N 0 H = 0 := by ext i j; simp [finiteGUE]
  simp_rw [h, add_zero, integral_const, probReal_univ, one_smul]

/-- The deterministic empirical measure is the image of the canonical real
law at zero noise, including all eigenvalue multiplicities. -/
theorem map_meanDeformedGUELaw_zero (N : Size) (A : Hermitian (N : ℕ)) :
    (meanDeformedGUELaw N 0 A : Measure ℝ).map Complex.ofReal = eigenvalueMeasure N A.val := by
  let μ : Measure ℂ := (meanDeformedGUELaw N 0 A : Measure ℝ).map Complex.ofReal
  let ν : Measure ℂ := eigenvalueMeasure N A.val
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff Complex.measurable_ofReal.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ν := isProbabilityMeasure_eigenvalueMeasure N A.val
  have heq : (⟨μ, inferInstance⟩ : FiniteMeasure ℂ) = ⟨ν, inferInstance⟩ := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    change (∫ x, f x ∂μ) = ∫ x, f x ∂ν
    have h (H : Hermitian (N : ℕ)) : (deformedGUEHermitian N 0 A H).val = A.val := by
      ext i j
      simp [deformedGUEHermitian, finiteGUE, Matrix.add_apply]
    rw [show μ = (meanHermitianEigenvalueMeasure (gaussianHermitianLaw (N : ℕ)) N
      (deformedGUEHermitian N 0 A)).map Complex.ofReal from rfl,
      integral_boundedContinuous_map_meanHermitianEigenvalueMeasure _ _ _
        (measurable_deformedGUEHermitian N 0 A) f]
    simp_rw [h, integral_const, probReal_univ, one_smul]
    rfl
  exact congrArg FiniteMeasure.toMeasure heq

/-- Quantitative reduction of the actual finite mean law to the scalar
Pastur equation, with the normalized trace fluctuation as the sole error. -/
theorem norm_pasturResidual_le_resolvent_fluctuation (N : Size)
    (A : Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s) (z : ℂ) (hz : 0 < z.im) :
    let α := cauchyTransform (meanDeformedGUELaw N s A : Measure ℝ) z
    let G := deformedGUEResolventCoordinates N A s z
    ‖α - cauchyTransform (meanDeformedGUELaw N 0 A : Measure ℝ) (z - (s : ℂ) * α)‖ ≤
      s * z.im⁻¹ ^ 2 * ∫ x, ‖Matrix.trace (G x) / (N : ℂ) - α‖ ∂stdGaussian (Coordinates(N)) := by
  dsimp only
  let α := cauchyTransform (meanDeformedGUELaw N s A : Measure ℝ) z
  let G := deformedGUEResolventCoordinates N A s z
  let γ := stdGaussian (Coordinates(N))
  let T := normalizedMatrixTraceCLM N
  let g (x : Coordinates(N)) := Matrix.trace (G x) / (N : ℂ)
  let U := ∫ x, G x ∂γ
  let w := z - (s : ℂ) * α
  let R := matrixResolvent N w A.val
  let L := algebraMap ℂ (Mat N) w - A.val
  have hnorm (x : Coordinates(N)) : ‖G x‖ ≤ z.im⁻¹ :=
    norm_deformedGUEResolventCoordinates_le N A s z hz x
  have hw : 0 < w.im := pastur_shift_im_pos s hs hz
    (im_cauchyTransform_neg (meanDeformedGUELaw N s A : Measure ℝ) z hz).le
  have hwle : z.im ≤ w.im := by
    dsimp [w]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hα : α.im ≤ 0 := (im_cauchyTransform_neg (meanDeformedGUELaw N s A : Measure ℝ) z hz).le
    linarith [mul_nonpos_of_nonneg_of_nonpos hs hα]
  have hRnorm : ‖R‖ ≤ z.im⁻¹ :=
    (by simpa only [R, operatorNorm, Matrix.l2_opNorm_toEuclideanCLM] using
      operatorNorm_matrixResolvent_le N A.val A.property w hw : ‖R‖ ≤ w.im⁻¹).trans (inv_anti₀ hz hwle)
  have hG := integrable_deformedGUEResolventCoordinates N A s z hz
  have hTg (x : Coordinates(N)) : T (G x) = g x := normalizedMatrixTraceCLM_apply N (G x)
  have hg : Integrable g γ := (T.integrable_comp hG).congr (ae_of_all _ hTg)
  have hgα : Integrable (fun x => g x - α) γ := hg.sub (integrable_const _)
  have hα : α = T U := by
    calc
      α = ∫ x, g x ∂γ := cauchyTransform_meanDeformedGUELaw_eq_coordinateTrace N A s z hz
      _ = T U := by simp_rw [← hTg]; exact T.integral_comp_comm hG
  have hsource : cauchyTransform (meanDeformedGUELaw N 0 A : Measure ℝ) w = T R := by
    rw [cauchyTransform_meanDeformedGUELaw_zero_eq_trace N A w hw, normalizedMatrixTraceCLM_apply]
  let Err := ∫ x, (g x - α) • G x ∂γ
  have hErr : Integrable (fun x => (g x - α) • G x) γ :=
    hgα.smul_bdd z.im⁻¹ hG.aestronglyMeasurable (ae_of_all _ hnorm)
  have hcenter : Err = (∫ x, g x • G x ∂γ) - α • U := by
    dsimp only [Err, U]
    simp_rw [sub_smul]
    have hgg : Integrable (fun x => g x • G x) γ :=
      hg.smul_bdd z.im⁻¹ hG.aestronglyMeasurable (ae_of_all _ hnorm)
    have haG : Integrable (fun x => α • G x) γ := hG.smul α
    rw [integral_sub hgg haG, integral_smul]
  have hshift : L = algebraMap ℂ (Mat N) z - A.val - ((s : ℂ) * α) • (1 : Mat N) := by
    dsimp [L, w]
    rw [map_sub, Algebra.algebraMap_eq_smul_one (R := ℂ) (A := Mat N) ((s : ℂ) * α)]
    abel
  have hEq : L * U = 1 + (s : ℂ) • Err := by
    have hstein := deformedGUEResolventCoordinates_stein N A s hs z hz
    change (algebraMap ℂ (Mat N) z - A.val) * U = 1 + (s : ℂ) • ∫ x, g x • G x ∂γ at hstein
    rw [hshift, sub_mul, Matrix.smul_mul, Matrix.one_mul, hstein, hcenter, smul_sub, smul_smul]
    abel
  have hinv : R * L = 1 := Ring.inverse_mul_cancel _ (isUnit_shift_of_isHermitian N A.val A.property w hw)
  have hdiff : U - R = (s : ℂ) • (R * Err) := by
    have he := congrArg (fun M : Mat N => R * M) hEq
    change R * (L * U) = R * (1 + (s : ℂ) • Err) at he
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at he
    exact sub_eq_of_eq_add (by rw [he, add_comm])
  have hErrNorm : ‖Err‖ ≤ z.im⁻¹ * ∫ x, ‖g x - α‖ ∂γ := by
    calc
      _ ≤ ∫ x, ‖(g x - α) • G x‖ ∂γ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, z.im⁻¹ * ‖g x - α‖ ∂γ := integral_mono hErr.norm (hgα.norm.const_mul _)
        (fun x => by
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hnorm x) (norm_nonneg _))
      _ = _ := integral_const_mul _ _
  change ‖α - cauchyTransform (meanDeformedGUELaw N 0 A : Measure ℝ) w‖ ≤
    s * z.im⁻¹ ^ 2 * ∫ x, ‖g x - α‖ ∂γ
  calc
    _ = ‖T (U - R)‖ := by rw [map_sub, hsource, hα]
    _ ≤ ‖U - R‖ := by simpa only [T, normalizedMatrixTraceCLM_apply] using norm_normalized_matrixTrace_le N (U - R)
    _ = s * ‖R * Err‖ := by rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    _ ≤ s * (z.im⁻¹ * (z.im⁻¹ * ∫ x, ‖g x - α‖ ∂γ)) := by
      apply mul_le_mul_of_nonneg_left _ hs
      exact (norm_mul_le _ _).trans (mul_le_mul hRnorm hErrNorm (norm_nonneg _) (by positivity))
    _ = _ := by ring

end HeatFlow
