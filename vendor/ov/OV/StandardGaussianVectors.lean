module

public import OV.GUEModel

/-! # Standard complex Gaussian columns and finite unitary invariance -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp

namespace OV.MatrixModel

noncomputable def standardComplexVectorLaw (N : ℕ) : Measure (EuclideanSpace ℂ (Fin N)) :=
  (stdGaussian (EuclideanSpace ℂ (Fin N))).map (fun v => (Real.sqrt 2)⁻¹ • v)

instance standardComplexVectorLaw_probability (N : ℕ) :
    IsProbabilityMeasure (standardComplexVectorLaw N) := by
  unfold standardComplexVectorLaw
  infer_instance

theorem standardComplexVectorLaw_eq_pi (N : ℕ) :
    (Measure.pi (fun _ : Fin N => standardComplexGaussian)).map (toLp 2) =
      standardComplexVectorLaw N := by
  have he := Measure.pi_map_pi (μ := fun _ : Fin N => stdGaussian ℂ)
    (f := fun _ (z : ℂ) => (Real.sqrt 2)⁻¹ • z) (fun _ => by fun_prop)
  change (Measure.pi (fun _ : Fin N => stdGaussian ℂ)).map
    (fun x i => (Real.sqrt 2)⁻¹ • x i) = Measure.pi (fun _ : Fin N => standardComplexGaussian) at he
  rw [← he, Measure.map_map (by fun_prop) (by fun_prop), standardComplexVectorLaw,
    ← stdGaussian_complex_pi, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

theorem standardComplexVectorLaw_unitary {N : ℕ} (U : UnitaryMatrix N) :
    (standardComplexVectorLaw N).map (unitaryVectorEquiv U) = standardComplexVectorLaw N := by
  rw [standardComplexVectorLaw, Measure.map_map (unitaryVectorEquiv U).continuous.measurable
    (by fun_prop)]
  have he : (unitaryVectorEquiv U) ∘ (fun v => (Real.sqrt 2)⁻¹ • v) =
      (fun v => (Real.sqrt 2)⁻¹ • v) ∘ (unitaryVectorEquiv U) := by
    funext v
    exact (unitaryVectorRealEquiv U).map_smul _ _
  rw [he, ← Measure.map_map (by fun_prop) (unitaryVectorEquiv U).continuous.measurable,
    stdGaussian_unitary_invariant]

def firstCoordinates (N : ℕ) (v : ℕ → ℂ) : EuclideanSpace ℂ (Fin N) :=
  toLp 2 (fun i => v i.val)

theorem measurable_firstCoordinates (N : ℕ) : Measurable (firstCoordinates N) := by
  exact (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval (fun _ => by fun_prop))

theorem gaussianColumnLaw_firstCoordinates (N : ℕ) :
    gaussianColumnLaw.map (firstCoordinates N) = standardComplexVectorLaw N := by
  have hi : iIndepFun (fun (i : Fin N) (v : ℕ → ℂ) => v i.val) gaussianColumnLaw :=
    (iIndepFun_infinitePi (fun _ : ℕ => measurable_id)).precomp Fin.val_injective
  have hh := hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply i.val).aemeasurable)
  have hc (i : Fin N) : gaussianColumnLaw.map (fun v => v i.val) = standardComplexGaussian :=
    Measure.infinitePi_map_eval _ _
  simp_rw [hc] at hh
  change gaussianColumnLaw.map ((toLp 2) ∘ (fun (v : ℕ → ℂ) (i : Fin N) => v i.val)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), hh, standardComplexVectorLaw_eq_pi]

end OV.MatrixModel
