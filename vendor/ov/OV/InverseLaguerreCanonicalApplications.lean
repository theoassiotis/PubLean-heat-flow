module

public import OV.InverseLaguerreConsistency

/-! # Inverse-Laguerre limits under the Assiotis–Najnudel boundary hypotheses

Normalization, exact orbital consistency, and the coherent array law are
constructed internally in the full source parameter range. No consistency
hypothesis is passed to the following applications.
-/

@[expose] public section

open Matrix MeasureTheory Filter Set
open scoped Topology

namespace OV.Ensembles

noncomputable def canonicalInverseLaguerreArrayLaw (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    ProbabilityMeasure InterlacingArray :=
  inverseLaguerreArrayLaw (inverseLaguerre_consistent β hβ η)

theorem canonicalInverseLaguerreArrayLaw_rowLaw (β : ℝ) (hβ : 0 < β) (η : ILParameter) (N : ℕ) :
    Orbital.rowLaw (canonicalInverseLaguerreArrayLaw β hβ η) N = inverseLaguerreRow β hβ.le η N :=
  inverseLaguerreArrayLaw_rowLaw (inverseLaguerre_consistent β hβ η) N

/-- Almost-sure locally uniform convergence of the literal IL characteristic
polynomials at z/N; the boundary law and all positive-boundary conclusions
are included. The boundary hypotheses are Assiotis–Najnudel, Theorems 1.16 and 3.6. -/
theorem inverseLaguerre_convergence_from_AN (β : ℝ) (hβ : 0 < β) (η : ILParameter)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num))) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      (canonicalInverseLaguerreArrayLaw β hβ η).map ω =
        (canonicalInverseLaguerreInput β hβ η).boundaryLaw B ∧
      ∀ᵐ a ∂(canonicalInverseLaguerreArrayLaw β hβ η : Measure InterlacingArray),
        Conditions a.normalizedRows (ω a) ∧ PositiveBoundary (ω a) ∧
        (∀ z : ℂ, E (ω a) z =
          Complex.exp (((-(ω a).gamma1 + ∑' i, (ω a).pos i : ℝ) : ℂ) * z) *
            (∏' i, (1 - z * ((ω a).pos i : ℂ)))) ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K :=
  inverseLaguerre_convergence_of_consistent (inverseLaguerre_consistent β hβ η) B

/-- Canonical beta=2 matrix law, without a matrix-consistency input. Its
spectral rows are the actual normalized IL densities; identification with a
Lebesgue matrix density also uses the separate Weyl integration theorem. -/
theorem canonicalInverseLaguerreMatrixInput (η : ILParameter) :
    InverseLaguerreMatrixInput η := by
  have hc := inverseLaguerre_consistent 2 (by norm_num) η
  norm_num only [InverseLaguerreConsistency, div_self (by norm_num : (2 : ℝ) ≠ 0)] at hc
  exact inverseLaguerreMatrixInput_of_consistent hc

noncomputable def canonicalInverseLaguerreMatrixLaw (η : ILParameter) :
    ProbabilityMeasure MatrixModel.InfiniteHermitian :=
  (canonicalInverseLaguerreMatrixInput η).matrixLaw

theorem canonicalInverseLaguerreMatrixLaw_spectralRows (η : ILParameter) (N : ℕ) :
    MatrixModel.spectralRows (canonicalInverseLaguerreMatrixLaw η) N =
      inverseLaguerreRow 2 (by norm_num) η N :=
  (canonicalInverseLaguerreMatrixInput η).matrixLaw_spectralRows N

theorem inverseLaguerre_matrix_convergence_from_AN (η : ILParameter)
    (B : Orbital.BoundaryTheorems 1 zero_lt_one) :
    ∃ ω : MatrixModel.InfiniteHermitian → Parameters, Measurable ω ∧
      (canonicalInverseLaguerreMatrixLaw η).map ω =
        (canonicalInverseLaguerreMatrixInput η).boundaryLaw B ∧
      ∀ᵐ A ∂(canonicalInverseLaguerreMatrixLaw η : Measure MatrixModel.InfiniteHermitian),
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun (N : ℕ) (z : ℂ) => Matrix.det (1 - (z / (N : ℂ)) • (MatrixModel.corner N A).val))
            (E (ω A)) atTop K :=
  inverseLaguerre_matrix_convergence (canonicalInverseLaguerreMatrixInput η) B

end OV.Ensembles
