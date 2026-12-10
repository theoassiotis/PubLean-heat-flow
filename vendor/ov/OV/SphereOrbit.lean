module

public import OV.UnitaryGaussian

/-! # Haar columns as the unique invariant law on the complex unit sphere -/

@[expose] public section

open Matrix MeasureTheory Set WithLp

namespace OV.MatrixModel

def unitaryColumn {N : ℕ} (i : Fin N) (U : UnitaryMatrix N) : EuclideanSpace ℂ (Fin N) :=
  toLp 2 (fun j => (U : Matrix (Fin N) (Fin N) ℂ) j i)

theorem continuous_unitaryColumn {N : ℕ} (i : Fin N) : Continuous (unitaryColumn i) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun j =>
    (continuous_subtype_val : Continuous
      (Subtype.val : UnitaryMatrix N → Matrix (Fin N) (Fin N) ℂ)).matrix_elem j i))

theorem unitaryColumn_mul {N : ℕ} (i : Fin N) (U V : UnitaryMatrix N) :
    unitaryColumn i (U * V) = unitaryVectorEquiv U (unitaryColumn i V) := by
  rw [unitaryVectorEquiv_apply]
  apply (WithLp.equiv 2 (Fin N → ℂ)).injective
  funext j
  change ((U * V : UnitaryMatrix N) : Matrix (Fin N) (Fin N) ℂ) j i =
    ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ fun k => (V : Matrix (Fin N) (Fin N) ℂ) k i) j
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem continuous_unitaryVectorAction (N : ℕ) :
    Continuous (fun p : UnitaryMatrix N × EuclideanSpace ℂ (Fin N) => unitaryVectorEquiv p.1 p.2) := by
  change Continuous (fun p : UnitaryMatrix N × EuclideanSpace ℂ (Fin N) =>
    toLp 2 ((p.1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ p.2))
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  change Continuous (fun p : UnitaryMatrix N × EuclideanSpace ℂ (Fin N) =>
    ∑ j, (p.1 : Matrix (Fin N) (Fin N) ℂ) i j * p.2 j)
  apply continuous_finsetSum
  intro j _
  exact (((continuous_subtype_val : Continuous
    (Subtype.val : UnitaryMatrix N → Matrix (Fin N) (Fin N) ℂ)).matrix_elem i j).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd)

theorem haar_vector_orbit_eq_column {N : ℕ} (v : EuclideanSpace ℂ (Fin (N + 1)))
    (hv : ‖v‖ = 1) (i : Fin (N + 1)) :
    (unitaryHaar (N + 1)).map (fun U => unitaryVectorEquiv U v) =
      (unitaryHaar (N + 1)).map (unitaryColumn i) := by
  obtain ⟨V, hV⟩ := exists_unitary_column v hv i
  have heV : unitaryColumn i V = v := by
    apply (WithLp.equiv 2 (Fin (N + 1) → ℂ)).injective
    exact funext hV
  have he : (fun U : UnitaryMatrix (N + 1) => unitaryVectorEquiv U v) =
      unitaryColumn i ∘ (fun U => U * V) := by
    funext U
    rw [Function.comp_apply, unitaryColumn_mul, heV]
  rw [he, ← Measure.map_map (continuous_unitaryColumn i).measurable (measurable_mul_const V),
    map_mul_right_eq_self]

/-- Haar columns are the unique unitary-invariant probability law supported on
the unit sphere. The support hypothesis excludes the possible atom at zero. -/
theorem sphere_invariant_eq_column (N : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin (N + 1)))) [IsProbabilityMeasure μ]
    (hi : ∀ U : UnitaryMatrix (N + 1), μ.map (unitaryVectorEquiv U) = μ)
    (hsphere : ∀ᵐ v ∂μ, ‖v‖ = 1) (i : Fin (N + 1)) :
    μ = (unitaryHaar (N + 1)).map (unitaryColumn i) := by
  ext s hs
  have hm : Measurable (fun p : EuclideanSpace ℂ (Fin (N + 1)) × UnitaryMatrix (N + 1) =>
      unitaryVectorEquiv p.2 p.1) :=
    ((continuous_unitaryVectorAction (N + 1)).comp continuous_swap).measurable
  have hpre := hm hs
  calc
    _ = ∫⁻ _ : UnitaryMatrix (N + 1), μ s ∂unitaryHaar (N + 1) := by simp
    _ = ∫⁻ U, μ ((unitaryVectorEquiv U) ⁻¹' s) ∂unitaryHaar (N + 1) := by
      apply lintegral_congr
      intro U
      rw [← Measure.map_apply (unitaryVectorEquiv U).continuous.measurable hs, hi U]
    _ = (μ.prod (unitaryHaar (N + 1)))
        ((fun p => unitaryVectorEquiv p.2 p.1) ⁻¹' s) := (Measure.prod_apply_symm hpre).symm
    _ = ∫⁻ v, (unitaryHaar (N + 1)) ((fun U => unitaryVectorEquiv U v) ⁻¹' s) ∂μ :=
      Measure.prod_apply hpre
    _ = ∫⁻ _ : EuclideanSpace ℂ (Fin (N + 1)),
        ((unitaryHaar (N + 1)).map (unitaryColumn i)) s ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hsphere] with v hv
      have hmv : Measurable (fun U : UnitaryMatrix (N + 1) => unitaryVectorEquiv U v) :=
        ((continuous_unitaryVectorAction (N + 1)).comp
          (continuous_id.prodMk continuous_const)).measurable
      rw [← Measure.map_apply hmv hs, haar_vector_orbit_eq_column v hv i]
    _ = _ := by simp

/-- A Haar column has exactly the normalized complex Gaussian vector law. -/
theorem normalizedGaussian_eq_haar_column (N : ℕ) (i : Fin (N + 1)) :
    normalizedGaussian (N + 1) = (unitaryHaar (N + 1)).map (unitaryColumn i) :=
  sphere_invariant_eq_column N _ normalizedGaussian_unitary_invariant
    (normalizedGaussian_ae_norm_one N) i

end OV.MatrixModel
