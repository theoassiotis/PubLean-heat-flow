module

public import OV.HuaPickrellConsistency

/-! # Hua–Pickrell limits under the Assiotis–Najnudel boundary hypotheses

The actual finite-dimensional density normalization and orbital consistency
hold for beta>0, Re(s)>-1/2, with arbitrary Im(s).
-/

@[expose] public section

open Matrix MeasureTheory Filter Set
open scoped Topology

namespace OV.Ensembles

noncomputable def canonicalHuaPickrellArrayLaw (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    ProbabilityMeasure InterlacingArray :=
  huaPickrellArrayLaw (huaPickrell_consistent β hβ s)

theorem canonicalHuaPickrellArrayLaw_rowLaw (β : ℝ) (hβ : 0 < β) (s : HPParameter) (N : ℕ) :
    Orbital.rowLaw (canonicalHuaPickrellArrayLaw β hβ s) N = huaPickrellRow β hβ.le s N :=
  huaPickrellArrayLaw_rowLaw (huaPickrell_consistent β hβ s) N

/-- Almost-sure locally uniform convergence of the literal HP products at
z/N, with the full random boundary law. No finite ensemble input remains. -/
theorem huaPickrell_convergence_from_AN (β : ℝ) (hβ : 0 < β) (s : HPParameter)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num))) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      (canonicalHuaPickrellArrayLaw β hβ s).map ω =
        (canonicalHuaPickrellInput β hβ s).boundaryLaw B ∧
      ∀ᵐ a ∂(canonicalHuaPickrellArrayLaw β hβ s : Measure InterlacingArray),
        Conditions a.normalizedRows (ω a) ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K :=
  huaPickrell_convergence_of_consistent (huaPickrell_consistent β hβ s) B

/-- Beta=2 invariant orbital lift, with the actual normalized HP spectral
row densities; its identification as a Lebesgue matrix density is separate. -/
theorem canonicalHuaPickrellMatrixInput (s : HPParameter) : HuaPickrellMatrixInput s := by
  have hc := huaPickrell_consistent 2 (by norm_num) s
  norm_num only [HuaPickrellConsistency, div_self (by norm_num : (2 : ℝ) ≠ 0)] at hc
  exact huaPickrellMatrixInput_of_consistent hc

noncomputable def canonicalHuaPickrellMatrixLaw (s : HPParameter) :
    ProbabilityMeasure MatrixModel.InfiniteHermitian :=
  (canonicalHuaPickrellMatrixInput s).matrixLaw

theorem canonicalHuaPickrellMatrixLaw_spectralRows (s : HPParameter) (N : ℕ) :
    MatrixModel.spectralRows (canonicalHuaPickrellMatrixLaw s) N = huaPickrellRow 2 (by norm_num) s N :=
  (canonicalHuaPickrellMatrixInput s).matrixLaw_spectralRows N

theorem huaPickrell_matrix_convergence_from_AN (s : HPParameter)
    (B : Orbital.BoundaryTheorems 1 zero_lt_one) :
    ∃ ω : MatrixModel.InfiniteHermitian → Parameters, Measurable ω ∧
      (canonicalHuaPickrellMatrixLaw s).map ω = (canonicalHuaPickrellMatrixInput s).boundaryLaw B ∧
      ∀ᵐ A ∂(canonicalHuaPickrellMatrixLaw s : Measure MatrixModel.InfiniteHermitian),
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun (N : ℕ) (z : ℂ) => Matrix.det (1 - (z / (N : ℂ)) • (MatrixModel.corner N A).val))
            (E (ω A)) atTop K :=
  huaPickrell_matrix_convergence (canonicalHuaPickrellMatrixInput s) B

end OV.Ensembles
