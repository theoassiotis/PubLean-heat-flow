module

public import OV.HermitianCompression
public import Mathlib.MeasureTheory.Constructions.Projective

/-! # Corner arrays and uniqueness of infinite Hermitian laws -/

@[expose] public section

open Matrix MeasureTheory Set Topology

namespace OV.MatrixModel

/-- Ordered eigenvalues of every principal corner. -/
noncomputable def cornerArray (A : InfiniteHermitian) : InterlacingArray where
  row N := eigenvalues (corner N A)
  interlaces N := by
    have h := eigenvalues_interlace (corner (N + 1) A)
    simpa only [restrict_corner] using h

theorem continuous_cornerArray : Continuous cornerArray := by
  apply InterlacingArray.isClosedEmbedding_row.isInducing.continuous_iff.mpr
  exact continuous_pi (fun N => (continuous_eigenvalues N).comp (continuous_corner N))

theorem measurable_cornerArray : Measurable cornerArray := continuous_cornerArray.measurable

/-- Flattening entries gives a measurable embedding into a countable product. -/
def entries (A : InfiniteHermitian) (p : ℕ × ℕ) : ℂ := A.val p.1 p.2

theorem measurableEmbedding_entries : MeasurableEmbedding entries := by
  have hm : MeasurableSet {A : Matrix ℕ ℕ ℂ | A.IsHermitian} :=
    (Matrix.isClosed_setOfPred_isHermitian : IsClosed {A : Matrix ℕ ℕ ℂ | A.IsHermitian}).measurableSet
  change MeasurableEmbedding ((MeasurableEquiv.curry ℕ ℕ ℂ).symm ∘
    (Subtype.val : InfiniteHermitian → Matrix ℕ ℕ ℂ))
  exact (MeasurableEquiv.curry ℕ ℕ ℂ).symm.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe hm)

/-- Read an arbitrary finite set of entries from a large enough corner. -/
def selectEntries (S : Finset (ℕ × ℕ)) (N : ℕ)
    (h : ∀ p ∈ S, p.1 < N ∧ p.2 < N) (A : Hermitian N) (p : S) : ℂ :=
  A.val ⟨p.val.1, (h p.val p.property).1⟩ ⟨p.val.2, (h p.val p.property).2⟩

theorem measurable_selectEntries (S : Finset (ℕ × ℕ)) (N : ℕ)
    (h : ∀ p ∈ S, p.1 < N ∧ p.2 < N) : Measurable (selectEntries S N h) := by
  apply Measurable.of_eval
  intro p
  exact ((continuous_subtype_val : Continuous (Subtype.val : Hermitian N →
    Matrix (Fin N) (Fin N) ℂ)).matrix_elem _ _).measurable

theorem eq_of_corner_laws_eq (μ ν : Measure InfiniteHermitian)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ N, μ.map (corner N) = ν.map (corner N)) : μ = ν := by
  apply measurableEmbedding_entries.map_injective
  let P := fun S : Finset (ℕ × ℕ) => (μ.map entries).map S.restrict
  have : ∀ S, IsProbabilityMeasure (P S) := fun _ => inferInstance
  have hμ : IsProjectiveLimit (μ.map entries) P := fun _ => rfl
  apply hμ.unique
  intro S
  let N := S.sup (fun p => max p.1 p.2) + 1
  have hb : ∀ p ∈ S, p.1 < N ∧ p.2 < N := by
    intro p hp
    have hh := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
    exact ⟨lt_of_le_of_lt (le_max_left _ _ |>.trans hh) (Nat.lt_succ_self _),
      lt_of_le_of_lt (le_max_right _ _ |>.trans hh) (Nat.lt_succ_self _)⟩
  have he : S.restrict ∘ entries = selectEntries S N hb ∘ corner N := rfl
  change (ν.map entries).map S.restrict = (μ.map entries).map S.restrict
  rw [Measure.map_map S.measurable_restrict measurableEmbedding_entries.measurable,
    Measure.map_map S.measurable_restrict measurableEmbedding_entries.measurable, he,
    ← Measure.map_map (measurable_selectEntries S N hb) (measurable_corner N),
    ← Measure.map_map (measurable_selectEntries S N hb) (measurable_corner N), h N]

/-- Invariance of every finite corner, the marginal form of U(infinity)-invariance. -/
def InfiniteInvariant (μ : Measure InfiniteHermitian) : Prop :=
  ∀ N, UnitarilyInvariant (μ.map (corner N))

/-- Spectral corner laws determine an infinite invariant matrix law. -/
theorem invariant_eq_of_corner_spectral_laws_eq (μ ν : Measure InfiniteHermitian)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : InfiniteInvariant μ) (hν : InfiniteInvariant ν)
    (h : ∀ N, (μ.map (corner N)).map eigenvalues = (ν.map (corner N)).map eigenvalues) : μ = ν := by
  apply eq_of_corner_laws_eq μ ν
  intro N
  exact invariant_eq_of_spectral_law_eq _ _ (hμ N) (hν N) (h N)

/-- The array law determines an invariant infinite Hermitian law uniquely. -/
theorem invariant_eq_of_cornerArray_law_eq (μ ν : Measure InfiniteHermitian)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : InfiniteInvariant μ) (hν : InfiniteInvariant ν)
    (h : μ.map cornerArray = ν.map cornerArray) : μ = ν := by
  apply invariant_eq_of_corner_spectral_laws_eq μ ν hμ hν
  intro N
  have he := congrArg (fun ρ : Measure InterlacingArray => ρ.map (fun a => a.row N)) h
  rw [Measure.map_map (InterlacingArray.measurable_row N) measurable_cornerArray,
    Measure.map_map (InterlacingArray.measurable_row N) measurable_cornerArray] at he
  rw [Measure.map_map (measurable_eigenvalues N) (measurable_corner N),
    Measure.map_map (measurable_eigenvalues N) (measurable_corner N)]
  exact he

abbrev CornerRows := (N : ℕ) → Hermitian N

def cornerRows (A : InfiniteHermitian) : CornerRows := fun N => corner N A

theorem continuous_cornerRows : Continuous cornerRows := continuous_pi continuous_corner

theorem corner_entry_congr (r : CornerRows) {M N : ℕ} (h : M = N) (i j : ℕ)
    (hi : i < M) (hj : j < M) (hi' : i < N) (hj' : j < N) :
    (r M).val ⟨i, hi⟩ ⟨j, hj⟩ = (r N).val ⟨i, hi'⟩ ⟨j, hj'⟩ := by
  subst N
  rfl

/-- Assemble entries from finite corners. This is Hermitian even for an
inconsistent family, because the chosen level is symmetric in the two indices. -/
def assembleCorners (r : CornerRows) : InfiniteHermitian :=
  ⟨fun (i j : ℕ) => (r (max i j + 1)).val ⟨i, by omega⟩ ⟨j, by omega⟩, by
    apply Matrix.IsHermitian.ext
    intro i j
    change star ((r (max j i + 1)).val ⟨j, by omega⟩ ⟨i, by omega⟩) =
      (r (max i j + 1)).val ⟨i, by omega⟩ ⟨j, by omega⟩
    have he : max j i + 1 = max i j + 1 := by omega
    calc
      _ = star ((r (max i j + 1)).val ⟨j, by omega⟩ ⟨i, by omega⟩) :=
        congrArg star (corner_entry_congr r he j i (by omega) (by omega) (by omega) (by omega))
      _ = _ := (r (max i j + 1)).property.apply ⟨i, by omega⟩ ⟨j, by omega⟩⟩

theorem continuous_assembleCorners : Continuous assembleCorners := by
  unfold assembleCorners
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((continuous_subtype_val : Continuous (Subtype.val : Hermitian (max i j + 1) →
    Matrix (Fin (max i j + 1)) (Fin (max i j + 1)) ℂ)).matrix_elem _ _).comp
      (continuous_apply (max i j + 1))

@[simp] theorem assemble_cornerRows (A : InfiniteHermitian) : assembleCorners (cornerRows A) = A := rfl

theorem isClosedEmbedding_cornerRows : IsClosedEmbedding cornerRows := by
  have he := (show Function.LeftInverse assembleCorners cornerRows from assemble_cornerRows).isEmbedding
    continuous_assembleCorners continuous_cornerRows
  refine ⟨he, ?_⟩
  have hr : range cornerRows = {r : CornerRows | cornerRows (assembleCorners r) = r} := by
    ext r
    constructor
    · rintro ⟨A, rfl⟩
      change cornerRows (assembleCorners (cornerRows A)) = cornerRows A
      rw [assemble_cornerRows]
    · intro h
      exact ⟨assembleCorners r, h⟩
  rw [hr]
  exact isClosed_eq (continuous_cornerRows.comp continuous_assembleCorners) continuous_id

def CompatibleCorners (r : CornerRows) : Prop :=
  ∀ K N (h : K ≤ N), restrict h (r N) = r K

theorem range_cornerRows : range cornerRows = {r | CompatibleCorners r} := by
  ext r
  constructor
  · rintro ⟨A, rfl⟩ K N h
    exact restrict_corner h A
  · intro h
    refine ⟨assembleCorners r, ?_⟩
    funext K
    apply Subtype.ext
    ext i j
    let M := max i.val j.val + 1
    have hM : M ≤ K := by dsimp [M]; omega
    have hi : i.val < M := by dsimp [M]; omega
    have hj : j.val < M := by dsimp [M]; omega
    have he := congrArg (fun A : Hermitian M => A.val ⟨i.val, hi⟩ ⟨j.val, hj⟩) (h M K hM)
    change (r K).val (Fin.castLE hM ⟨i.val, hi⟩) (Fin.castLE hM ⟨j.val, hj⟩) =
      (r M).val ⟨i.val, hi⟩ ⟨j.val, hj⟩ at he
    have hei : Fin.castLE hM ⟨i.val, hi⟩ = i := Fin.ext rfl
    have hej : Fin.castLE hM ⟨j.val, hj⟩ = j := Fin.ext rfl
    rw [hei, hej] at he
    exact he.symm

theorem measurableSet_compatibleCorners : MeasurableSet {r | CompatibleCorners r} := by
  rw [← range_cornerRows]
  exact isClosedEmbedding_cornerRows.isClosed_range.measurableSet

end OV.MatrixModel
