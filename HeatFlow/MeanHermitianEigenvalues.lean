module

public import HeatFlow.HermitianZeroMoments
public import HeatFlow.GUEAdapter
public import OV.HermitianSpectrum
public import OV.MatrixSpectralIdentities

/-!
Actual real mean empirical laws for measurable Hermitian random matrices.
This constructs the finite law rather than assuming a mean measure exists.
The canonical deformed-GUE specialization supplies its exact second moment.
No mean weak convergence or deformed-GUE limiting law is asserted.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Matrix
open scoped ENNReal Topology

namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual real mean empirical eigenvalue measure, with size-dependent
ordered eigenvalues and all algebraic multiplicities retained. -/
def meanHermitianEigenvalueMeasure (P : Measure Ω) (N : Size)
    (B : Ω → OV.MatrixModel.Hermitian (N : ℕ)) : Measure ℝ :=
  ((N : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : Fin (N : ℕ),
    P.map (fun ω => (OV.MatrixModel.eigenvalues (B ω)).x i)

theorem measurable_ordered_eigenvalue {N : Size}
    (B : Ω → OV.MatrixModel.Hermitian (N : ℕ)) (hB : Measurable B) (i : Fin (N : ℕ)) :
    Measurable (fun ω => (OV.MatrixModel.eigenvalues (B ω)).x i) :=
  (OV.Tuple.measurable_entry i).comp ((OV.MatrixModel.measurable_eigenvalues (N : ℕ)).comp hB)

theorem meanHermitianEigenvalueMeasure_univ
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Size)
    (B : Ω → OV.MatrixModel.Hermitian (N : ℕ)) (hB : Measurable B) :
    meanHermitianEigenvalueMeasure P N B Set.univ = 1 := by
  have hmap (i : Fin (N : ℕ)) :
      P.map (fun ω => (OV.MatrixModel.eigenvalues (B ω)).x i) Set.univ = 1 := by
    rw [Measure.map_apply (measurable_ordered_eigenvalue B hB i) MeasurableSet.univ]
    simp
  have hN : ((N : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast N.pos.ne'
  simp only [meanHermitianEigenvalueMeasure, smul_apply, smul_eq_mul,
    sum_apply, hmap, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top _)

theorem isProbabilityMeasure_meanHermitianEigenvalueMeasure
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Size)
    (B : Ω → OV.MatrixModel.Hermitian (N : ℕ)) (hB : Measurable B) :
    IsProbabilityMeasure (meanHermitianEigenvalueMeasure P N B) :=
  ⟨meanHermitianEigenvalueMeasure_univ P N B hB⟩

/-- The mean eigenvalue law packaged as an actual probability measure. -/
def meanHermitianEigenvalueLaw (P : Measure Ω) [IsProbabilityMeasure P] (N : Size)
    (B : Ω → OV.MatrixModel.Hermitian (N : ℕ)) (hB : Measurable B) : ProbabilityMeasure ℝ :=
  ⟨meanHermitianEigenvalueMeasure P N B, isProbabilityMeasure_meanHermitianEigenvalueMeasure P N B hB⟩

theorem integrable_meanHermitianEigenvalueMeasure
    (P : Measure Ω) (N : Size) (B : Ω → OV.MatrixModel.Hermitian (N : ℕ))
    (hB : Measurable B) (f : ℝ → ℝ) (hfm : Measurable f)
    (hf : ∀ i, Integrable (fun ω => f ((OV.MatrixModel.eigenvalues (B ω)).x i)) P) :
    Integrable f (meanHermitianEigenvalueMeasure P N B) := by
  have hN : ((N : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast N.pos.ne'
  have hsum : Integrable f (∑ i : Fin (N : ℕ),
      P.map (fun ω => (OV.MatrixModel.eigenvalues (B ω)).x i)) := by
    apply integrable_finsetSum_measure.mpr
    intro i _
    exact (integrable_map_measure hfm.aestronglyMeasurable
      (measurable_ordered_eigenvalue B hB i).aemeasurable).mpr (hf i)
  exact hsum.smul_measure (ENNReal.inv_ne_top.mpr hN)

/-- The defining expectation formula for the actual real mean law. -/
theorem integral_meanHermitianEigenvalueMeasure
    (P : Measure Ω) (N : Size) (B : Ω → OV.MatrixModel.Hermitian (N : ℕ))
    (hB : Measurable B) (f : ℝ → ℝ) (hfm : Measurable f)
    (hf : ∀ i, Integrable (fun ω => f ((OV.MatrixModel.eigenvalues (B ω)).x i)) P) :
    (∫ x, f x ∂meanHermitianEigenvalueMeasure P N B) =
      ∫ ω, ((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N : ℕ),
        f ((OV.MatrixModel.eigenvalues (B ω)).x i) ∂P := by
  have hfmap (i : Fin (N : ℕ)) :
      Integrable f (P.map (fun ω => (OV.MatrixModel.eigenvalues (B ω)).x i)) :=
    (integrable_map_measure hfm.aestronglyMeasurable
      (measurable_ordered_eigenvalue B hB i).aemeasurable).mpr (hf i)
  rw [meanHermitianEigenvalueMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun i _ => hfmap i), integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => hf i)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_map (measurable_ordered_eigenvalue B hB i).aemeasurable hfm.aestronglyMeasurable


/-- Integrability against the actual mean law implies integrability of every
individual eigenvalue test, since the finite averaging weights are positive. -/
theorem integrable_ordered_eigenvalue_comp_of_mean_integrable
    (P : Measure Ω) (N : Size) (B : Ω → OV.MatrixModel.Hermitian (N : ℕ))
    (hB : Measurable B) (f : ℝ → ℝ) (hfm : Measurable f)
    (hf : Integrable f (meanHermitianEigenvalueMeasure P N B)) (i : Fin (N : ℕ)) :
    Integrable (fun ω => f ((OV.MatrixModel.eigenvalues (B ω)).x i)) P := by
  have hN : ((N : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast N.pos.ne'
  have hsum : Integrable f (∑ j : Fin (N : ℕ),
      P.map (fun ω => (OV.MatrixModel.eigenvalues (B ω)).x j)) :=
    (integrable_smul_measure (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.mpr hN)).mp hf
  have hmap := integrable_finsetSum_measure.mp hsum i (Finset.mem_univ i)
  exact (integrable_map_measure hfm.aestronglyMeasurable
    (measurable_ordered_eigenvalue B hB i).aemeasurable).mp hmap

/-- An arbitrary integrable measurable test against the actual mean law gives
the expected unnormalized sum of its ordered eigenvalue evaluations. -/
theorem integral_sum_ordered_eigenvalues_eq_mul_mean
    (P : Measure Ω) (N : Size) (B : Ω → OV.MatrixModel.Hermitian (N : ℕ))
    (hB : Measurable B) (f : ℝ → ℝ) (hfm : Measurable f)
    (hf : Integrable f (meanHermitianEigenvalueMeasure P N B)) :
    (∫ ω, ∑ i : Fin (N : ℕ), f ((OV.MatrixModel.eigenvalues (B ω)).x i) ∂P) =
      (N : ℕ) * ∫ x, f x ∂meanHermitianEigenvalueMeasure P N B := by
  rw [integral_meanHermitianEigenvalueMeasure P N B hB f hfm
    (integrable_ordered_eigenvalue_comp_of_mean_integrable P N B hB f hfm hf),
    integral_const_mul]
  have hN : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  field_simp

theorem sum_ordered_eigenvalues_sq_eq_frobeniusEnergy (N : Size)
    (B : OV.MatrixModel.Hermitian (N : ℕ)) :
    (∑ i : Fin (N : ℕ), (OV.MatrixModel.eigenvalues B).x i ^ 2) = frobeniusEnergy N B.val := by
  rw [← OV.MatrixModel.sum_eigenvalues B (fun x : ℝ => x ^ 2)]
  exact sum_eigenvalues_sq_eq_frobeniusEnergy N B.val B.property

theorem integrable_ordered_eigenvalue_sq
    (P : Measure Ω) (N : Size) (B : Ω → OV.MatrixModel.Hermitian (N : ℕ))
    (hB : Measurable B) (henergy : Integrable (fun ω => frobeniusEnergy N (B ω).val) P)
    (i : Fin (N : ℕ)) :
    Integrable (fun ω => (OV.MatrixModel.eigenvalues (B ω)).x i ^ 2) P := by
  apply henergy.mono' ((measurable_ordered_eigenvalue B hB i).pow_const 2).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [← sum_ordered_eigenvalues_sq_eq_frobeniusEnergy N (B ω)]
  exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem integrable_sq_meanHermitianEigenvalueMeasure
    (P : Measure Ω) (N : Size) (B : Ω → OV.MatrixModel.Hermitian (N : ℕ))
    (hB : Measurable B) (henergy : Integrable (fun ω => frobeniusEnergy N (B ω).val) P) :
    Integrable (fun x : ℝ => x ^ 2) (meanHermitianEigenvalueMeasure P N B) :=
  integrable_meanHermitianEigenvalueMeasure P N B hB _ (by fun_prop)
    (integrable_ordered_eigenvalue_sq P N B hB henergy)

/-- The actual real mean empirical second moment equals the expected normalized
Frobenius energy. Its integrability is supplied explicitly by `henergy`. -/
theorem integral_sq_meanHermitianEigenvalueMeasure
    (P : Measure Ω) (N : Size) (B : Ω → OV.MatrixModel.Hermitian (N : ℕ))
    (hB : Measurable B) (henergy : Integrable (fun ω => frobeniusEnergy N (B ω).val) P) :
    (∫ x : ℝ, x ^ 2 ∂meanHermitianEigenvalueMeasure P N B) =
      ∫ ω, frobeniusEnergy N (B ω).val / (N : ℕ) ∂P := by
  rw [integral_meanHermitianEigenvalueMeasure P N B hB _ (by fun_prop)
    (integrable_ordered_eigenvalue_sq P N B hB henergy)]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  change ((N : ℕ) : ℝ)⁻¹ * (∑ i : Fin (N : ℕ), (OV.MatrixModel.eigenvalues (B ω)).x i ^ 2) = _
  rw [sum_ordered_eigenvalues_sq_eq_frobeniusEnergy N (B ω)]
  exact inv_mul_eq_div _ _


/-- Finite Frobenius expectation also supplies the first absolute moment of
the actual real mean law. -/
theorem integrable_id_meanHermitianEigenvalueMeasure
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Size)
    (B : Ω → OV.MatrixModel.Hermitian (N : ℕ)) (hB : Measurable B)
    (henergy : Integrable (fun ω => frobeniusEnergy N (B ω).val) P) :
    Integrable (fun x : ℝ => x) (meanHermitianEigenvalueMeasure P N B) := by
  have := isProbabilityMeasure_meanHermitianEigenvalueMeasure P N B hB
  have hsq := integrable_sq_meanHermitianEigenvalueMeasure P N B hB henergy
  exact ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hsq).integrable (by norm_num)

theorem integral_eigenvalueMeasure_eq_ordered (N : Size)
    (B : OV.MatrixModel.Hermitian (N : ℕ)) (f : ℂ → ℝ) :
    (∫ z, f z ∂eigenvalueMeasure N B.val) =
      ((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N : ℕ), f ((OV.MatrixModel.eigenvalues B).x i : ℂ) := by
  rw [integral_eigenvalueMeasure_of_isHermitian N B.val B.property,
    OV.MatrixModel.sum_eigenvalues B (fun x : ℝ => f (x : ℂ))]

/-- Bounded continuous complex tests against the embedded real mean law equal
expectations of tests against the literal empirical complex eigenvalue measure. -/
theorem integral_boundedContinuous_meanHermitianEigenvalueMeasure
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Size)
    (B : Ω → OV.MatrixModel.Hermitian (N : ℕ)) (hB : Measurable B)
    (f : BoundedContinuousFunction ℂ ℝ) :
    (∫ x : ℝ, f (x : ℂ) ∂meanHermitianEigenvalueMeasure P N B) =
      ∫ ω, ∫ z, f z ∂eigenvalueMeasure N (B ω).val ∂P := by
  have hf : ∀ i, Integrable (fun ω => f ((OV.MatrixModel.eigenvalues (B ω)).x i : ℂ)) P := by
    intro i
    apply (integrable_const ‖f‖).mono'
      (f.continuous.measurable.comp (Complex.measurable_ofReal.comp
        (measurable_ordered_eigenvalue B hB i))).aestronglyMeasurable
    exact ae_of_all P fun ω => f.norm_coe_le_norm _
  rw [integral_meanHermitianEigenvalueMeasure P N B hB _ (by fun_prop) hf]
  apply integral_congr_ae
  exact ae_of_all P fun ω => (integral_eigenvalueMeasure_eq_ordered N (B ω) f).symm


/-- Equivalent bounded-test bridge after embedding the actual real mean law
into the complex plane. -/
theorem integral_boundedContinuous_map_meanHermitianEigenvalueMeasure
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Size)
    (B : Ω → OV.MatrixModel.Hermitian (N : ℕ)) (hB : Measurable B)
    (f : BoundedContinuousFunction ℂ ℝ) :
    (∫ z, f z ∂(meanHermitianEigenvalueMeasure P N B).map Complex.ofReal) =
      ∫ ω, ∫ z, f z ∂eigenvalueMeasure N (B ω).val ∂P := by
  rw [integral_map Complex.measurable_ofReal.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact integral_boundedContinuous_meanHermitianEigenvalueMeasure P N B hB f

/-- The canonical finite GUE is Hermitian at every sample, since it is a real
multiple of a Hermitian matrix. -/
theorem finiteGUE_isHermitian (N : Size) (s : ℝ)
    (H : OV.MatrixModel.Hermitian (N : ℕ)) : (finiteGUE N s H).IsHermitian := by
  change (((Real.sqrt (s / ((N : ℕ) : ℝ)) : ℝ) : ℂ) • H.val).IsHermitian
  exact H.property.smul (by simp [IsSelfAdjoint])

/-- The globally Hermitian canonical deformed GUE map. -/
def deformedGUEHermitian (N : Size) (s : ℝ) (A : OV.MatrixModel.Hermitian (N : ℕ))
    (H : OV.MatrixModel.Hermitian (N : ℕ)) : OV.MatrixModel.Hermitian (N : ℕ) :=
  ⟨A.val + finiteGUE N s H, A.property.add (finiteGUE_isHermitian N s H)⟩

theorem measurable_deformedGUEHermitian (N : Size) (s : ℝ)
    (A : OV.MatrixModel.Hermitian (N : ℕ)) : Measurable (deformedGUEHermitian N s A) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval_matrix
  intro i j
  exact measurable_const.add ((measurable_finiteGUE N s).eval_matrix (i := i) (j := j))

/-- The actual real mean empirical probability law for the canonical deformed
GUE model, on its size-dependent OV probability space. -/
def meanDeformedGUELaw (N : Size) (s : ℝ) (A : OV.MatrixModel.Hermitian (N : ℕ)) :
    ProbabilityMeasure ℝ :=
  meanHermitianEigenvalueLaw (OV.MatrixModel.gaussianHermitianLaw (N : ℕ)) N
    (deformedGUEHermitian N s A) (measurable_deformedGUEHermitian N s A)

theorem integrable_sq_meanDeformedGUELaw (N : Size) (s : ℝ) (hs : 0 ≤ s)
    (A : OV.MatrixModel.Hermitian (N : ℕ)) :
    Integrable (fun x : ℝ => x ^ 2) (meanDeformedGUELaw N s A : Measure ℝ) :=
  integrable_sq_meanHermitianEigenvalueMeasure _ N _ (measurable_deformedGUEHermitian N s A)
    ((finiteGUE_elliptic N s hs).integrable_frobeniusEnergy_add A.val)

/-- Exact second moment of the constructed real mean deformed-GUE law. -/
theorem integral_sq_meanDeformedGUELaw (N : Size) (s : ℝ) (hs : 0 ≤ s)
    (A : OV.MatrixModel.Hermitian (N : ℕ)) :
    (∫ x : ℝ, x ^ 2 ∂(meanDeformedGUELaw N s A : Measure ℝ)) =
      frobeniusEnergy N A.val / (N : ℕ) + s := by
  rw [show (meanDeformedGUELaw N s A : Measure ℝ) = meanHermitianEigenvalueMeasure
    (OV.MatrixModel.gaussianHermitianLaw (N : ℕ)) N (deformedGUEHermitian N s A) from rfl]
  rw [integral_sq_meanHermitianEigenvalueMeasure _ N _ (measurable_deformedGUEHermitian N s A)
    ((finiteGUE_elliptic N s hs).integrable_frobeniusEnergy_add A.val)]
  exact (finiteGUE_elliptic N s hs).integral_normalized_frobeniusEnergy_add A.val

theorem integral_sq_meanDeformedGUELaw_le (N : Size) (s : ℝ) (hs : 0 ≤ s)
    (A : OV.MatrixModel.Hermitian (N : ℕ)) :
    (∫ x : ℝ, x ^ 2 ∂(meanDeformedGUELaw N s A : Measure ℝ)) ≤ operatorNorm N A.val ^ 2 + s := by
  rw [integral_sq_meanDeformedGUELaw N s hs A]
  have hb := frobeniusEnergy_le_mul_operatorNorm_sq N A.val
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
  have hnorm : frobeniusEnergy N A.val / (N : ℕ) ≤ operatorNorm N A.val ^ 2 :=
    (div_le_iff₀ hN).mpr (by simpa only [mul_comm] using hb)
  linarith


/-- The actual canonical mean law has finite first absolute moment. -/
theorem integrable_id_meanDeformedGUELaw (N : Size) (s : ℝ) (hs : 0 ≤ s)
    (A : OV.MatrixModel.Hermitian (N : ℕ)) :
    Integrable (fun x : ℝ => x) (meanDeformedGUELaw N s A : Measure ℝ) :=
  ((memLp_two_iff_integrable_sq (by fun_prop)).mpr
    (integrable_sq_meanDeformedGUELaw N s hs A)).integrable (by norm_num)

/-- The exact expectation bridge for arbitrary integrable measurable tests of
the canonical deformed-GUE ordered spectrum. -/
theorem integral_sum_meanDeformedGUELaw (N : Size) (s : ℝ)
    (A : OV.MatrixModel.Hermitian (N : ℕ)) (f : ℝ → ℝ) (hfm : Measurable f)
    (hf : Integrable f (meanDeformedGUELaw N s A : Measure ℝ)) :
    (∫ H, ∑ i : Fin (N : ℕ),
      f ((OV.MatrixModel.eigenvalues (deformedGUEHermitian N s A H)).x i)
        ∂OV.MatrixModel.gaussianHermitianLaw (N : ℕ)) =
      (N : ℕ) * ∫ x, f x ∂(meanDeformedGUELaw N s A : Measure ℝ) :=
  integral_sum_ordered_eigenvalues_eq_mul_mean _ N _ (measurable_deformedGUEHermitian N s A) f hfm hf

end HeatFlow
