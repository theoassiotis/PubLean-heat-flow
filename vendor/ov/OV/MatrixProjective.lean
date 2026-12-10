module

public import OV.MatrixArrays
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-! # Kolmogorov extension for consistent Hermitian corner laws -/

@[expose] public section

open Matrix MeasureTheory Set Topology

namespace OV.MatrixModel

def CoherentMatrixLaws (μ : (N : ℕ) → ProbabilityMeasure (Hermitian N)) : Prop :=
  ∀ K N (h : K ≤ N), (μ N : Measure (Hermitian N)).map (restrict h) = μ K

def selectCorners (S : Finset ℕ) (N : ℕ) (hS : ∀ i ∈ S, i ≤ N)
    (A : Hermitian N) (i : S) : Hermitian i := restrict (hS i.val i.property) A

theorem measurable_selectCorners (S : Finset ℕ) (N : ℕ) (hS : ∀ i ∈ S, i ≤ N) :
    Measurable (selectCorners S N hS) :=
  Measurable.of_eval (fun _ => (continuous_restrict _).measurable)

noncomputable def cornerSubsetLaw (μ : (N : ℕ) → ProbabilityMeasure (Hermitian N))
    (S : Finset ℕ) : Measure ((i : S) → Hermitian i) :=
  (μ (S.sup id) : Measure (Hermitian (S.sup id))).map
    (selectCorners S (S.sup id) (fun _ hi => Finset.le_sup (f := id) hi))

instance cornerSubsetLaw_probability (μ : (N : ℕ) → ProbabilityMeasure (Hermitian N))
    (S : Finset ℕ) : IsProbabilityMeasure (cornerSubsetLaw μ S) := by
  unfold cornerSubsetLaw
  infer_instance

theorem CoherentMatrixLaws.subsetLaw_at_level
    {μ : (N : ℕ) → ProbabilityMeasure (Hermitian N)} (hc : CoherentMatrixLaws μ)
    (S : Finset ℕ) (N : ℕ) (hS : ∀ i ∈ S, i ≤ N) :
    cornerSubsetLaw μ S = (μ N : Measure (Hermitian N)).map (selectCorners S N hS) := by
  have hm : S.sup id ≤ N := Finset.sup_le hS
  rw [cornerSubsetLaw, ← hc _ N hm,
    Measure.map_map (measurable_selectCorners _ _ _) (continuous_restrict hm).measurable]
  rfl

theorem CoherentMatrixLaws.projective
    {μ : (N : ℕ) → ProbabilityMeasure (Hermitian N)} (hc : CoherentMatrixLaws μ) :
    IsProjectiveMeasureFamily (cornerSubsetLaw μ) := by
  intro I J hJI
  have hm : Measurable (Finset.restrict₂ hJI : ((i : I) → Hermitian i) → (j : J) → Hermitian j) :=
    Measurable.of_eval (fun j : J => measurable_pi_apply (⟨j.val, hJI j.property⟩ : I))
  rw [hc.subsetLaw_at_level J (I.sup id) (fun _ hi => Finset.le_sup (f := id) (hJI hi)),
    cornerSubsetLaw, Measure.map_map hm (measurable_selectCorners _ _ _)]
  rfl

noncomputable def rawMatrixLaw {μ : (N : ℕ) → ProbabilityMeasure (Hermitian N)}
    (hc : CoherentMatrixLaws μ) : Measure CornerRows :=
  projectiveLimit (cornerSubsetLaw μ) hc.projective

instance rawMatrixLaw_probability {μ : (N : ℕ) → ProbabilityMeasure (Hermitian N)}
    (hc : CoherentMatrixLaws μ) : IsProbabilityMeasure (rawMatrixLaw hc) := by
  unfold rawMatrixLaw
  infer_instance

theorem rawMatrixLaw_projective {μ : (N : ℕ) → ProbabilityMeasure (Hermitian N)}
    (hc : CoherentMatrixLaws μ) : IsProjectiveLimit (rawMatrixLaw hc) (cornerSubsetLaw μ) :=
  isProjectiveLimit_projectiveLimit hc.projective

theorem rawMatrixLaw_eval {μ : (N : ℕ) → ProbabilityMeasure (Hermitian N)}
    (hc : CoherentMatrixLaws μ) (N : ℕ) :
    (rawMatrixLaw hc).map (Function.eval N) = μ N := by
  classical
  let S : Finset ℕ := {N}
  let i : S := ⟨N, by simp [S]⟩
  have he := congrArg (fun ν : Measure ((j : S) → Hermitian j) => ν.map (Function.eval i))
    (rawMatrixLaw_projective hc S)
  rw [Measure.map_map (measurable_pi_apply i) S.measurable_restrict,
    hc.subsetLaw_at_level S N (by simp [S]),
    Measure.map_map (measurable_pi_apply i) (measurable_selectCorners _ _ _)] at he
  have he' : (rawMatrixLaw hc).map (Function.eval N) = (μ N : Measure (Hermitian N)).map id := he
  simpa only [Measure.map_id] using he'

theorem rawMatrixLaw_ae_compatible {μ : (N : ℕ) → ProbabilityMeasure (Hermitian N)}
    (hc : CoherentMatrixLaws μ) : ∀ᵐ r ∂rawMatrixLaw hc, CompatibleCorners r := by
  classical
  apply ae_all_iff.mpr
  intro K
  apply ae_all_iff.mpr
  intro N
  apply ae_all_iff.mpr
  intro hKN
  let S : Finset ℕ := {K, N}
  let k : S := ⟨K, by simp [S]⟩
  let n : S := ⟨N, by simp [S]⟩
  have hp : MeasurableSet {r : (i : S) → Hermitian i | restrict hKN (r n) = r k} :=
    (isClosed_eq ((continuous_restrict hKN).comp (continuous_apply n))
      (continuous_apply k)).measurableSet
  have hs : ∀ i ∈ S, i ≤ N := by
    intro i hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> omega
  have he := rawMatrixLaw_projective hc S
  rw [hc.subsetLaw_at_level S N hs] at he
  have ha : ∀ᵐ r ∂(rawMatrixLaw hc).map S.restrict, restrict hKN (r n) = r k := by
    rw [he]
    apply (ae_map_iff (measurable_selectCorners _ _ _).aemeasurable hp).mpr
    exact Filter.Eventually.of_forall (fun A => restrict_comp _ _ A)
  exact (ae_map_iff S.measurable_restrict.aemeasurable hp).mp ha

/-- The infinite Hermitian probability law with the given consistent corners. -/
noncomputable def infiniteMatrixLaw {μ : (N : ℕ) → ProbabilityMeasure (Hermitian N)}
    (hc : CoherentMatrixLaws μ) : ProbabilityMeasure InfiniteHermitian :=
  ⟨(rawMatrixLaw hc).map assembleCorners, inferInstance⟩

theorem infiniteMatrixLaw_corner {μ : (N : ℕ) → ProbabilityMeasure (Hermitian N)}
    (hc : CoherentMatrixLaws μ) (N : ℕ) :
    (infiniteMatrixLaw hc : Measure InfiniteHermitian).map (corner N) = μ N := by
  change ((rawMatrixLaw hc).map assembleCorners).map (corner N) = _
  rw [Measure.map_map (measurable_corner N) continuous_assembleCorners.measurable]
  have he : (corner N ∘ assembleCorners) =ᵐ[rawMatrixLaw hc] Function.eval N := by
    filter_upwards [rawMatrixLaw_ae_compatible hc] with r hr
    have hmem : r ∈ range cornerRows := by rw [range_cornerRows]; exact hr
    obtain ⟨A, rfl⟩ := hmem
    rw [Function.comp_apply, assemble_cornerRows]
    rfl
  rw [Measure.map_congr he, rawMatrixLaw_eval]

theorem infiniteMatrixLaw_unique {μ : (N : ℕ) → ProbabilityMeasure (Hermitian N)}
    (hc : CoherentMatrixLaws μ) (M : ProbabilityMeasure InfiniteHermitian)
    (hM : ∀ N, (M : Measure InfiniteHermitian).map (corner N) = μ N) : M = infiniteMatrixLaw hc := by
  apply ProbabilityMeasure.toMeasure_injective
  apply eq_of_corner_laws_eq
  intro N
  rw [hM N, infiniteMatrixLaw_corner]

theorem infiniteMatrixLaw_invariant {μ : (N : ℕ) → ProbabilityMeasure (Hermitian N)}
    (hc : CoherentMatrixLaws μ) (hμ : ∀ N, UnitarilyInvariant (μ N : Measure (Hermitian N))) :
    InfiniteInvariant (infiniteMatrixLaw hc : Measure InfiniteHermitian) := by
  intro N
  rw [infiniteMatrixLaw_corner]
  exact hμ N

/-- Corner marginals of any infinite matrix law are consistent. -/
theorem coherentMatrixLaws_corners (M : ProbabilityMeasure InfiniteHermitian) :
    CoherentMatrixLaws (fun N => M.map (corner N)) := by
  intro K N h
  change ((M : Measure InfiniteHermitian).map (corner N)).map (restrict h) =
    (M : Measure InfiniteHermitian).map (corner K)
  rw [Measure.map_map (continuous_restrict h).measurable (measurable_corner N)]
  rfl

/-- Consistency is exactly the condition for unique infinite matrix realisation. -/
noncomputable def matrixLawEquivCorners : ProbabilityMeasure InfiniteHermitian ≃
    {μ : (N : ℕ) → ProbabilityMeasure (Hermitian N) // CoherentMatrixLaws μ} where
  toFun M := ⟨fun N => M.map (corner N), coherentMatrixLaws_corners M⟩
  invFun μ := infiniteMatrixLaw μ.property
  left_inv M := (infiniteMatrixLaw_unique (coherentMatrixLaws_corners M) M (fun _ => rfl)).symm
  right_inv μ := by
    apply Subtype.ext
    funext N
    apply ProbabilityMeasure.toMeasure_injective
    exact infiniteMatrixLaw_corner μ.property N

end OV.MatrixModel
