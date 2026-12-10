module

public import OV.InfiniteConjugation

/-! # Finite-corner invariance is exactly U(infinity) invariance

The group and its action are actual direct-limit and conjugation constructions.
No probabilistic boundary theorem, density, or moment hypothesis is used.
-/

@[expose] public section

open Matrix MeasureTheory

namespace OV.MatrixModel

/-- Invariance under conjugation by each finite unitary block, extended by
the identity on all remaining coordinates. -/
def FiniteBlockInvariant (μ : Measure InfiniteHermitian) : Prop :=
  ∀ N (U : UnitaryMatrix N), μ.map (infiniteConjugate U) = μ

/-- Invariance under the action of the actual direct-limit group U(infinity). -/
def UnitaryInfinityInvariant (μ : Measure InfiniteHermitian) : Prop :=
  ∀ U : UnitaryInfinity, μ.map (fun A => U • A) = μ

theorem eq_of_large_corner_laws (N : ℕ) (μ ν : Measure InfiniteHermitian)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ K, N ≤ K → μ.map (corner K) = ν.map (corner K)) : μ = ν := by
  apply eq_of_corner_laws_eq μ ν
  intro K
  let L := max N K
  have hKL : K ≤ L := le_max_right N K
  calc
    μ.map (corner K) = (μ.map (corner L)).map (restrict hKL) := by
      rw [Measure.map_map (continuous_restrict hKL).measurable (measurable_corner L)]
      rfl
    _ = (ν.map (corner L)).map (restrict hKL) := by rw [h L (le_max_left N K)]
    _ = ν.map (corner K) := by
      rw [Measure.map_map (continuous_restrict hKL).measurable (measurable_corner L)]
      rfl

theorem infiniteInvariant_iff_finiteBlockInvariant (μ : Measure InfiniteHermitian)
    [IsProbabilityMeasure μ] : InfiniteInvariant μ ↔ FiniteBlockInvariant μ := by
  constructor
  · intro h N U
    apply eq_of_large_corner_laws N (μ.map (infiniteConjugate U)) μ
    intro K hNK
    rw [Measure.map_map (measurable_corner K) (measurable_infiniteConjugate U)]
    have he : corner K ∘ infiniteConjugate U =
        conjugate (extendUnitaryTo hNK U) ∘ corner K :=
      funext (fun A => corner_infiniteConjugate_of_ge U A hNK)
    have hmU : Measurable (conjugate (extendUnitaryTo hNK U)) :=
      ((continuous_conjugate K).comp (continuous_const.prodMk continuous_id)).measurable
    rw [he, ← Measure.map_map hmU (measurable_corner K)]
    exact h K (extendUnitaryTo hNK U)
  · intro h N U
    have hmU : Measurable (conjugate U) :=
      ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
    change (μ.map (corner N)).map (conjugate U) = μ.map (corner N)
    rw [Measure.map_map hmU (measurable_corner N)]
    have he : conjugate U ∘ corner N = corner N ∘ infiniteConjugate U := by
      funext A
      change conjugate U (corner N A) = corner N (infiniteConjugate U A)
      rw [corner_infiniteConjugate_of_ge U A (le_refl N), extendUnitaryTo_self]
    rw [he, ← Measure.map_map (measurable_corner N) (measurable_infiniteConjugate U), h N U]

theorem finiteBlockInvariant_iff_unitaryInfinityInvariant (μ : Measure InfiniteHermitian) :
    FiniteBlockInvariant μ ↔ UnitaryInfinityInvariant μ := by
  constructor
  · intro h U
    obtain ⟨N, V, rfl⟩ := DirectLimit.exists_eq_mk unitarySystem U
    exact h N V
  · intro h N U
    have he := h (unitaryInfinityOf N U)
    simpa only [unitaryInfinityOf_smul] using he

/-- The original marginal formulation agrees with literal invariance under
H -> U H U*, for every U in the standard direct-limit unitary group.
This theorem has no AN, OV classification, or extra mathematical assumptions. -/
theorem infiniteInvariant_iff_unitaryInfinityInvariant (μ : Measure InfiniteHermitian)
    [IsProbabilityMeasure μ] : InfiniteInvariant μ ↔ UnitaryInfinityInvariant μ :=
  (infiniteInvariant_iff_finiteBlockInvariant μ).trans (finiteBlockInvariant_iff_unitaryInfinityInvariant μ)

end OV.MatrixModel
