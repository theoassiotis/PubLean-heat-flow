module

public import OV.WeylChamberMeasure

/-! # From a spectral density to an actual entry-Lebesgue matrix density -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital OV.Ensembles

noncomputable def weightedChamberMeasure {N : ℕ} (w : Tuple N → ℝ≥0∞) : Measure (Tuple N) :=
  (chamberVolume N).withDensity (fun x => ENNReal.ofReal (vandermondePower 2 x.x) * w x)

noncomputable def weightedHermitianMeasure {N : ℕ} (w : Tuple N → ℝ≥0∞) : Measure (Hermitian N) :=
  (hermitianLebesgue N).withDensity (fun A => w (eigenvalues A))

theorem weightedHermitianMeasure_map {N : ℕ} (w : Tuple N → ℝ≥0∞) (hw : Measurable w) :
    (weightedHermitianMeasure w).map eigenvalues = weylConstant N • weightedChamberMeasure w := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hD : Measurable (fun x : Tuple N => ENNReal.ofReal (vandermondePower 2 x.x)) :=
    ((measurable_vandermondePower 2 N).comp Tuple.measurable_x).ennreal_ofReal
  rw [lintegral_map hf (measurable_eigenvalues N)]
  change (∫⁻ A, f (eigenvalues A) ∂(hermitianLebesgue N).withDensity (fun A => w (eigenvalues A))) = _
  have hwA : Measurable (fun A : Hermitian N => w (eigenvalues A)) := hw.comp (measurable_eigenvalues N)
  have hfA : Measurable (fun A : Hermitian N => f (eigenvalues A)) := hf.comp (measurable_eigenvalues N)
  have hwf : Measurable (fun x : Tuple N => w x * f x) := hw.mul hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hwA hfA]
  simp only [Pi.mul_apply]
  rw [← lintegral_map hwf (measurable_eigenvalues N), hermitianLebesgue_map_eigenvalues,
    lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hD hwf,
    lintegral_smul_measure]
  change _ = weylConstant N * ∫⁻ x, f x ∂(chamberVolume N).withDensity
    (fun x => ENNReal.ofReal (vandermondePower 2 x.x) * w x)
  have hDw : Measurable (fun x : Tuple N => ENNReal.ofReal (vandermondePower 2 x.x) * w x) := hD.mul hw
  rw [lintegral_withDensity_eq_lintegral_mul _ hDw hf]
  simp only [Pi.mul_apply, mul_assoc, smul_eq_mul]

theorem weightedHermitianMeasure_invariant {N : ℕ} (w : Tuple N → ℝ≥0∞) (hw : Measurable w) :
    UnitarilyInvariant (weightedHermitianMeasure w) := by
  intro U
  let e := conjugationMeasurableEquiv U
  change ((hermitianLebesgue N).withDensity (fun A => w (eigenvalues A))).map e = _
  have hwA : Measurable (fun A : Hermitian N => w (eigenvalues A)) := hw.comp (measurable_eigenvalues N)
  rw [map_withDensity_equiv _ e hwA]
  have hi : (hermitianLebesgue N).map e = hermitianLebesgue N := hermitianLebesgue_invariant N U
  rw [hi]
  apply withDensity_congr_ae
  exact Filter.Eventually.of_forall (fun A => congrArg w (eigenvalues_conjugate (star U) A))

theorem weightedHermitianMeasure_mass {N : ℕ} (w : Tuple N → ℝ≥0∞) (hw : Measurable w) :
    weightedHermitianMeasure w univ = weylConstant N * weightedChamberMeasure w univ := by
  have h := congrArg (fun μ : Measure (Tuple N) => μ univ) (weightedHermitianMeasure_map w hw)
  simpa only [Measure.map_apply (measurable_eigenvalues N) MeasurableSet.univ, preimage_univ,
    smul_apply, smul_eq_mul] using h

theorem weightedHermitianMeasure_finitePositiveMass {N : ℕ}
    (w : Tuple N → ℝ≥0∞) (hw : Measurable w) (h : FinitePositiveMass (weightedChamberMeasure w)) :
    FinitePositiveMass (weightedHermitianMeasure w) := by
  constructor
  · rw [weightedHermitianMeasure_mass w hw]
    exact ENNReal.mul_pos_iff.mpr ⟨weylConstant_pos N, h.positive⟩
  · rw [weightedHermitianMeasure_mass w hw]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (weylConstant_ne_top N)) h.finite

/-- Normalization cancels the exact Weyl scalar, giving the prescribed row law. -/
theorem normalized_weightedHermitianMeasure_map {N : ℕ}
    (w : Tuple N → ℝ≥0∞) (hw : Measurable w) (h : FinitePositiveMass (weightedChamberMeasure w)) :
    ((normalize (weightedHermitianMeasure w) (weightedHermitianMeasure_finitePositiveMass w hw h) :
      Measure (Hermitian N)).map eigenvalues) =
      (normalize (weightedChamberMeasure w) h : Measure (Tuple N)) := by
  change ((weightedHermitianMeasure w univ)⁻¹ • weightedHermitianMeasure w).map eigenvalues = _
  rw [Measure.map_smul _ (measurable_eigenvalues N).aemeasurable, weightedHermitianMeasure_map w hw,
    weightedHermitianMeasure_mass w hw, smul_smul]
  change ((weylConstant N * weightedChamberMeasure w univ)⁻¹ * weylConstant N) • _ =
    (weightedChamberMeasure w univ)⁻¹ • _
  congr 1
  rw [ENNReal.mul_inv (Or.inl (weylConstant_pos N).ne') (Or.inl (weylConstant_ne_top N))]
  calc
    _ = ((weylConstant N)⁻¹ * weylConstant N) * (weightedChamberMeasure w univ)⁻¹ := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel (weylConstant_pos N).ne' (weylConstant_ne_top N), one_mul]

theorem normalized_weightedHermitianMeasure_invariant {N : ℕ}
    (w : Tuple N → ℝ≥0∞) (hw : Measurable w) (h : FinitePositiveMass (weightedChamberMeasure w)) :
    UnitarilyInvariant (normalize (weightedHermitianMeasure w)
      (weightedHermitianMeasure_finitePositiveMass w hw h) : Measure (Hermitian N)) := by
  intro U
  have hU : Measurable (conjugate U) := (conjugationMeasurableEquiv U).measurable
  change (((weightedHermitianMeasure w) univ)⁻¹ • weightedHermitianMeasure w).map (conjugate U) =
    ((weightedHermitianMeasure w) univ)⁻¹ • weightedHermitianMeasure w
  rw [Measure.map_smul _ hU.aemeasurable, weightedHermitianMeasure_invariant w hw U]

end OV.MatrixModel
