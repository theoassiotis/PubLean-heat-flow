module

public import OV.OrbitalProjective

/-!
# The unique coherent infinite array with prescribed row laws

The law constructed by Kolmogorov extension is concentrated on the closed
interlacing-array subspace. Pulling it back along the measurable row embedding
produces a probability law on the existing `InterlacingArray` type. Its finite
restrictions and row laws are proved, followed by uniqueness and the canonical
bijection between coherent array laws and coherent row-law sequences.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace OV.Orbital

theorem measurableEmbedding_arrayRows : MeasurableEmbedding InterlacingArray.row :=
  InterlacingArray.isClosedEmbedding_row.measurableEmbedding

theorem rawArrayLaw_ae_range {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) :
    ∀ᵐ r ∂rawArrayLaw hc, r ∈ Set.range InterlacingArray.row := by
  simpa only [InterlacingArray.range_row, Set.mem_ofPred_eq] using rawArrayLaw_ae_interlacing hc

/-- The coherent infinite array law with the given coherent row marginals. -/
noncomputable def infiniteArrayLaw {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) :
    ProbabilityMeasure InterlacingArray :=
  ⟨(rawArrayLaw hc).comap InterlacingArray.row,
    measurableEmbedding_arrayRows.isProbabilityMeasure_comap (rawArrayLaw_ae_range hc)⟩

/-- The construction recovers exactly Kolmogorov's product-space law. -/
theorem infiniteArrayLaw_rows {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) :
    (infiniteArrayLaw hc : Measure InterlacingArray).map InterlacingArray.row = rawArrayLaw hc := by
  change ((rawArrayLaw hc).comap InterlacingArray.row).map InterlacingArray.row = _
  rw [measurableEmbedding_arrayRows.map_comap,
    Measure.restrict_eq_self_of_ae_mem (rawArrayLaw_ae_range hc)]

/-- The entire finite-dimensional orbital distribution is preserved by the construction. -/
theorem infiniteArrayLaw_finite {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) (N : ℕ) :
    (infiniteArrayLaw hc : Measure InterlacingArray).map (Rows.ofArray N) =
      finiteLaw θ hθ N (μ N) := by
  have he := congrArg (fun ν : Measure RawRows => ν.map (Rows.ofRaw N)) (infiniteArrayLaw_rows hc)
  rw [Measure.map_map (Rows.measurable_ofRaw N) InterlacingArray.continuous_rows.measurable,
    rawArrayLaw_ofRaw hc] at he
  simpa only [Function.comp_def, Rows.ofRaw_array] using he

/-- Every row has exactly its prescribed probability law. -/
theorem infiniteArrayLaw_rowLaw {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) (N : ℕ) :
    rowLaw (infiniteArrayLaw hc) N = μ N := by
  apply ProbabilityMeasure.toMeasure_injective
  have he := congrArg (fun ν : Measure (Rows N) => ν.map (Rows.top N)) (infiniteArrayLaw_finite hc N)
  rw [Measure.map_map (Rows.measurable_top N) (Rows.measurable_ofArray N), finiteLaw_top] at he
  simpa only [Function.comp_def, Rows.top_ofArray, rowLaw, ProbabilityMeasure.toMeasure_map] using he

/-- The constructed law satisfies AN Definition 1.6. -/
theorem infiniteArrayLaw_coherent {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) :
    CoherentArrayLaw θ hθ (infiniteArrayLaw hc) := by
  intro N
  rw [infiniteArrayLaw_rowLaw, infiniteArrayLaw_finite]

/-- Any coherent array law is the projective limit of its prescribed finite-subset laws. -/
theorem CoherentArrayLaw.projectiveLimit {θ : ℝ} {hθ : 0 < θ}
    {M : ProbabilityMeasure InterlacingArray} (hc : CoherentArrayLaw θ hθ M) :
    IsProjectiveLimit ((M : Measure InterlacingArray).map InterlacingArray.row)
      (subsetLaw θ hθ (rowLaw M)) := by
  intro S
  rw [Measure.map_map S.measurable_restrict InterlacingArray.continuous_rows.measurable,
    hc.coherentRows.subsetLaw_at_level S (S.sup id) (fun _ hi => Finset.le_sup (f := id) hi),
    ← hc _, Measure.map_map (Rows.measurable_select _ _ _) (Rows.measurable_ofArray _)]
  congr 1
  funext a i
  exact (Rows.row_ofArray _ a).symm

/-- Uniqueness uses the whole finite-dimensional factorisation, rather than row marginals alone. -/
theorem CoherentArrayLaw.eq_infiniteArrayLaw {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hcμ : CoherentRows θ hθ μ)
    {M : ProbabilityMeasure InterlacingArray} (hcM : CoherentArrayLaw θ hθ M)
    (hrows : ∀ N, rowLaw M N = μ N) : M = infiniteArrayLaw hcμ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply measurableEmbedding_arrayRows.map_injective
  rw [infiniteArrayLaw_rows]
  have he := hcM.projectiveLimit
  have hm : rowLaw M = μ := funext hrows
  rw [hm] at he
  exact he.unique (rawArrayLaw_projectiveLimit hcμ)

/-- AN's canonical coupling: every coherent row sequence has exactly one coherent array law. -/
theorem existsUnique_coherentArrayLaw {θ : ℝ} {hθ : 0 < θ}
    {μ : (N : ℕ) → ProbabilityMeasure (Tuple N)} (hc : CoherentRows θ hθ μ) :
    ∃! M : ProbabilityMeasure InterlacingArray,
      CoherentArrayLaw θ hθ M ∧ ∀ N, rowLaw M N = μ N := by
  refine ⟨infiniteArrayLaw hc, ⟨infiniteArrayLaw_coherent hc, infiniteArrayLaw_rowLaw hc⟩, ?_⟩
  intro M hM
  exact hM.1.eq_infiniteArrayLaw hc hM.2

/-- Coherence is exactly the condition for a unique coherent infinite coupling to exist. -/
theorem coherentRows_iff_existsUnique (θ : ℝ) (hθ : 0 < θ)
    (μ : (N : ℕ) → ProbabilityMeasure (Tuple N)) :
    CoherentRows θ hθ μ ↔ ∃! M : ProbabilityMeasure InterlacingArray,
      CoherentArrayLaw θ hθ M ∧ ∀ N, rowLaw M N = μ N := by
  constructor
  · exact existsUnique_coherentArrayLaw
  · rintro ⟨M, ⟨hcM, hrows⟩, _⟩
    have he : rowLaw M = μ := funext hrows
    simpa only [he] using hcM.coherentRows

/-- The canonical bijection asserted between AN Definitions 1.6 and 1.8. -/
noncomputable def coherentArrayLawEquivRows (θ : ℝ) (hθ : 0 < θ) :
    {M : ProbabilityMeasure InterlacingArray // CoherentArrayLaw θ hθ M} ≃
      {μ : (N : ℕ) → ProbabilityMeasure (Tuple N) // CoherentRows θ hθ μ} where
  toFun M := ⟨rowLaw M.val, M.property.coherentRows⟩
  invFun μ := ⟨infiniteArrayLaw μ.property, infiniteArrayLaw_coherent μ.property⟩
  left_inv M := Subtype.ext (M.property.eq_infiniteArrayLaw M.property.coherentRows (fun _ => rfl)).symm
  right_inv μ := Subtype.ext (funext (infiniteArrayLaw_rowLaw μ.property))

end OV.Orbital
