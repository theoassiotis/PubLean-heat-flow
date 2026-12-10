module

public import OV.HuaPickrellNormalization
public import OV.InverseLaguerreNormalization
public import OV.EnsembleMatrixApplications

/-! # Ensemble convergence with no normalization assumptions

The normalized row laws are probability measures.
Only the orbital consistency identity and the Assiotis–Najnudel boundary theorems
are supplied to the infinite-dimensional applications.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace OV.Ensembles

noncomputable def huaPickrellArrayLaw {β : ℝ} {hβ : 0 < β} {s : HPParameter}
    (hc : HuaPickrellConsistency β hβ s) : ProbabilityMeasure InterlacingArray :=
  (huaPickrellInput_of_consistent (hβ := hβ) hc).arrayLaw

noncomputable def inverseLaguerreArrayLaw {β : ℝ} {hβ : 0 < β} {η : ILParameter}
    (hc : InverseLaguerreConsistency β hβ η) : ProbabilityMeasure InterlacingArray :=
  (inverseLaguerreInput_of_consistent (hβ := hβ) hc).arrayLaw

theorem huaPickrellArrayLaw_rowLaw {β : ℝ} {hβ : 0 < β} {s : HPParameter}
    (hc : HuaPickrellConsistency β hβ s) (N : ℕ) :
    Orbital.rowLaw (huaPickrellArrayLaw (hβ := hβ) hc) N = huaPickrellRow β hβ.le s N :=
  (huaPickrellInput_of_consistent (hβ := hβ) hc).rowLaw N

theorem inverseLaguerreArrayLaw_rowLaw {β : ℝ} {hβ : 0 < β} {η : ILParameter}
    (hc : InverseLaguerreConsistency β hβ η) (N : ℕ) :
    Orbital.rowLaw (inverseLaguerreArrayLaw (hβ := hβ) hc) N = inverseLaguerreRow β hβ.le η N :=
  (inverseLaguerreInput_of_consistent (hβ := hβ) hc).rowLaw N

/-- Hua–Pickrell convergence assumes orbital consistency and the Assiotis–Najnudel boundary hypotheses.
The normalizers are positive and finite in every dimension. -/
theorem huaPickrell_convergence_of_consistent {β : ℝ} {hβ : 0 < β} {s : HPParameter}
    (hc : HuaPickrellConsistency β hβ s)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num))) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      (huaPickrellArrayLaw (hβ := hβ) hc).map ω =
        (huaPickrellInput_of_consistent (hβ := hβ) hc).boundaryLaw B ∧
      ∀ᵐ a ∂(huaPickrellArrayLaw (hβ := hβ) hc : Measure InterlacingArray),
        Conditions a.normalizedRows (ω a) ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K :=
  huaPickrell_convergence (huaPickrellInput_of_consistent (hβ := hβ) hc) B

/-- Inverse-Laguerre convergence with internally proved normalization, and
all boundary restrictions following from positivity. -/
theorem inverseLaguerre_convergence_of_consistent {β : ℝ} {hβ : 0 < β} {η : ILParameter}
    (hc : InverseLaguerreConsistency β hβ η)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num))) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      (inverseLaguerreArrayLaw (hβ := hβ) hc).map ω =
        (inverseLaguerreInput_of_consistent (hβ := hβ) hc).boundaryLaw B ∧
      ∀ᵐ a ∂(inverseLaguerreArrayLaw (hβ := hβ) hc : Measure InterlacingArray),
        Conditions a.normalizedRows (ω a) ∧ PositiveBoundary (ω a) ∧
        (∀ z : ℂ, E (ω a) z =
          Complex.exp (((-(ω a).gamma1 + ∑' i, (ω a).pos i : ℝ) : ℂ) * z) *
            (∏' i, (1 - z * ((ω a).pos i : ℂ)))) ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K := by
  obtain ⟨ω, hω, hlaw, ha⟩ := inverseLaguerre_convergence
    (inverseLaguerreInput_of_consistent (hβ := hβ) hc) B
  refine ⟨ω, hω, hlaw, ?_⟩
  filter_upwards [ha] with a h
  exact ⟨h.1, ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- At beta=2 the source matrix input likewise requires consistency only. -/
theorem huaPickrellMatrixInput_of_consistent {s : HPParameter}
    (hc : Orbital.CoherentRows 1 zero_lt_one (huaPickrellRow 2 (by norm_num) s)) :
    HuaPickrellMatrixInput s := ⟨hpUnnormalized_mass 2 (by norm_num) s, hc⟩

theorem inverseLaguerreMatrixInput_of_consistent {η : ILParameter}
    (hc : Orbital.CoherentRows 1 zero_lt_one (inverseLaguerreRow 2 (by norm_num) η)) :
    InverseLaguerreMatrixInput η := ⟨ilUnnormalized_mass 2 (by norm_num) η, hc⟩

noncomputable def huaPickrellMatrixLaw {s : HPParameter}
    (hc : Orbital.CoherentRows 1 zero_lt_one (huaPickrellRow 2 (by norm_num) s)) :
    ProbabilityMeasure MatrixModel.InfiniteHermitian :=
  (huaPickrellMatrixInput_of_consistent hc).matrixLaw

noncomputable def inverseLaguerreMatrixLaw {η : ILParameter}
    (hc : Orbital.CoherentRows 1 zero_lt_one (inverseLaguerreRow 2 (by norm_num) η)) :
    ProbabilityMeasure MatrixModel.InfiniteHermitian :=
  (inverseLaguerreMatrixInput_of_consistent hc).matrixLaw

theorem huaPickrellMatrixLaw_spectralRows {s : HPParameter}
    (hc : Orbital.CoherentRows 1 zero_lt_one (huaPickrellRow 2 (by norm_num) s)) (N : ℕ) :
    MatrixModel.spectralRows (huaPickrellMatrixLaw hc) N = huaPickrellRow 2 (by norm_num) s N :=
  (huaPickrellMatrixInput_of_consistent hc).matrixLaw_spectralRows N

theorem inverseLaguerreMatrixLaw_spectralRows {η : ILParameter}
    (hc : Orbital.CoherentRows 1 zero_lt_one (inverseLaguerreRow 2 (by norm_num) η)) (N : ℕ) :
    MatrixModel.spectralRows (inverseLaguerreMatrixLaw hc) N = inverseLaguerreRow 2 (by norm_num) η N :=
  (inverseLaguerreMatrixInput_of_consistent hc).matrixLaw_spectralRows N

/-- The beta=2 matrix application with no external normalization premise. -/
theorem huaPickrell_matrix_convergence_of_consistent {s : HPParameter}
    (hc : Orbital.CoherentRows 1 zero_lt_one (huaPickrellRow 2 (by norm_num) s))
    (B : Orbital.BoundaryTheorems 1 zero_lt_one) :
    ∃ ω : MatrixModel.InfiniteHermitian → Parameters, Measurable ω ∧
      (huaPickrellMatrixLaw hc).map ω = (huaPickrellMatrixInput_of_consistent hc).boundaryLaw B ∧
      ∀ᵐ A ∂(huaPickrellMatrixLaw hc : Measure MatrixModel.InfiniteHermitian),
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun (N : ℕ) (z : ℂ) =>
              Matrix.det (1 - (z / (N : ℂ)) • (MatrixModel.corner N A).val))
            (E (ω A)) atTop K :=
  huaPickrell_matrix_convergence (huaPickrellMatrixInput_of_consistent hc) B

theorem inverseLaguerre_matrix_convergence_of_consistent {η : ILParameter}
    (hc : Orbital.CoherentRows 1 zero_lt_one (inverseLaguerreRow 2 (by norm_num) η))
    (B : Orbital.BoundaryTheorems 1 zero_lt_one) :
    ∃ ω : MatrixModel.InfiniteHermitian → Parameters, Measurable ω ∧
      (inverseLaguerreMatrixLaw hc).map ω = (inverseLaguerreMatrixInput_of_consistent hc).boundaryLaw B ∧
      ∀ᵐ A ∂(inverseLaguerreMatrixLaw hc : Measure MatrixModel.InfiniteHermitian),
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun (N : ℕ) (z : ℂ) =>
              Matrix.det (1 - (z / (N : ℂ)) • (MatrixModel.corner N A).val))
            (E (ω A)) atTop K :=
  inverseLaguerre_matrix_convergence (inverseLaguerreMatrixInput_of_consistent hc) B

end OV.Ensembles
