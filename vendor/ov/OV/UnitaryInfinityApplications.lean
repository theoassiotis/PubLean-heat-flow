module

public import OV.UnitaryInfinityInvariance
public import OV.PureBoundaryIdentification

/-! # Matrix convergence theorems with literal U(infinity) invariance -/

@[expose] public section

open Matrix MeasureTheory Filter Set
open scoped Topology

namespace OV
open MatrixModel

/-- The first assertion of Theorem 3.1, with the source's literal U(infinity)
invariance assumption. The boundary law uses the proved equivalent corner
formulation internally. -/
theorem theorem_3_1_convergence_unitaryInfinity (B : Orbital.BoundaryTheorems 1 zero_lt_one)
    (M : ProbabilityMeasure InfiniteHermitian)
    (hM : UnitaryInfinityInvariant (M : Measure InfiniteHermitian)) :
    ∃ ω : InfiniteHermitian → Parameters, Measurable ω ∧
      M.map ω = matrixBoundaryLaw B M ((infiniteInvariant_iff_unitaryInfinityInvariant _).mpr hM) ∧
      ∀ᵐ A ∂(M : Measure InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => Matrix.det (1 - (z / (N : ℂ)) • (corner N A).val))
          (E (ω A)) atTop K :=
  theorem_3_1_convergence B M ((infiniteInvariant_iff_unitaryInfinityInvariant _).mpr hM)

/-- The realisation assertion of Theorem 3.1 produces a law invariant under
the actual direct-limit group action. -/
theorem theorem_3_1_realisation_unitaryInfinity (B : Orbital.BoundaryTheorems 1 zero_lt_one)
    (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃ M : ProbabilityMeasure InfiniteHermitian,
      UnitaryInfinityInvariant (M : Measure InfiniteHermitian) ∧ MatrixRealisesLP M ρ := by
  obtain ⟨M, hi, hρ⟩ := theorem_3_1_realisation B ρ
  exact ⟨M, (infiniteInvariant_iff_unitaryInfinityInvariant _).mp hi, hρ⟩

namespace MatrixModel

/-- The concrete equation (8) law is invariant under literal U(infinity)
conjugation, without an AN input. -/
theorem equation8Law_unitaryInfinityInvariant (ω : Parameters) :
    UnitaryInfinityInvariant (equation8Law ω : Measure InfiniteHermitian) :=
  (infiniteInvariant_iff_unitaryInfinityInvariant _).mp (equation8Law_invariant ω)

end MatrixModel
end OV
