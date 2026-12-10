module

public import HeatFlow.EllipticEnsembleSymmetrization
public import HeatFlow.SchurLexicographicChamber
public import Mathlib.MeasureTheory.Measure.Count

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ENNReal NNReal

namespace HeatFlow

/-- Finite permutations carry their discrete sigma algebra for actual sampling. -/
instance schurPermutationMeasurableSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

instance schurPermutationDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- The actual uniform probability measure on all n! coordinate permutations. -/
def uniformSchurPermutationMeasure (n : ℕ) : Measure (Equiv.Perm (Fin n)) :=
  (n.factorial : ℝ≥0∞)⁻¹ • Measure.count

instance uniformSchurPermutationMeasure_probability (n : ℕ) :
    IsProbabilityMeasure (uniformSchurPermutationMeasure n) := by
  constructor
  simp only [uniformSchurPermutationMeasure, smul_apply, smul_eq_mul]
  have hc : (Measure.count : Measure (Equiv.Perm (Fin n))) Set.univ = (n.factorial : ℝ≥0∞) := by
    rw [Measure.count_apply_finite _ (Set.toFinite _)]
    simp [Fintype.card_perm]
  rw [hc]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero n) (by simp)

/-- Probability-valued uniform permutation sampler. -/
def uniformSchurPermutationLaw (n : ℕ) : ProbabilityMeasure (Equiv.Perm (Fin n)) :=
  ⟨uniformSchurPermutationMeasure n, inferInstance⟩

/-- Sampling map: reorder a tuple by the independently sampled permutation. -/
def schurUniformPermutationSample {n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → ℂ)) : Fin n → ℂ :=
  p.2 ∘ p.1.symm

theorem measurable_schurUniformPermutationSample (n : ℕ) :
    Measurable (@schurUniformPermutationSample n) := by
  apply measurable_from_prod_countable_right
  intro s
  exact Measurable.of_eval (fun i => measurable_pi_apply (s.symm i))

/-- Independent product sampling has exactly the finite uniform-mixture pushforward. -/
theorem map_uniformSchurPermutation_prod {n : ℕ} (ν : Measure (Fin n → ℂ)) [SFinite ν] :
    ((uniformSchurPermutationMeasure n).prod ν).map schurUniformPermutationSample =
      symmetrizeSchurMeasure ν := by
  ext s hs
  rw [Measure.map_apply (measurable_schurUniformPermutationSample n) hs,
    Measure.prod_apply ((measurable_schurUniformPermutationSample n) hs)]
  simp only [uniformSchurPermutationMeasure, lintegral_smul_measure, lintegral_count, tsum_fintype,
    symmetrizeSchurMeasure, smul_apply, smul_eq_mul]
  rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have hT : Measurable (fun x : Fin n → ℂ => x ∘ t.symm) :=
    Measurable.of_eval (fun i => measurable_pi_apply (t.symm i))
  exact (Measure.map_apply hT hs).symm

/-- The normalized ordered ensemble together with an independent uniform permutation gives the full law. -/
theorem map_uniformSchurPermutation_orderedEllipticPolynomialEnsemble (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) :
    ((uniformSchurPermutationMeasure (N : ℕ)).prod (orderedEllipticPolynomialEnsemble N c)).map
      schurUniformPermutationSample = ellipticPolynomialEnsemble N c := by
  let := orderedEllipticPolynomialEnsemble_isProbabilityMeasure N c hc
  rw [map_uniformSchurPermutation_prod, symmetrize_orderedEllipticPolynomialEnsemble]

/-- Reordering preserves the complete roots multiset, including multiplicities. -/
theorem schurUniformPermutationSample_roots {n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → ℂ)) :
    (List.ofFn (schurUniformPermutationSample p) : Multiset ℂ) = (List.ofFn p.2 : Multiset ℂ) := by
  exact Quotient.sound (Equiv.Perm.ofFn_comp_perm p.1.symm p.2)

/-- Each of the n! permutations has exactly the same sampling probability. -/
theorem uniformSchurPermutationMeasure_singleton (n : ℕ) (s : Equiv.Perm (Fin n)) :
    uniformSchurPermutationMeasure n {s} = (n.factorial : ℝ≥0∞)⁻¹ := by
  simp [uniformSchurPermutationMeasure]

/-- An independently sampled uniform permutation of any measurable random tuple realizes its symmetrization. -/
theorem map_uniformSchurPermutation_randomTuple {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {n : ℕ} (X : Ω → Fin n → ℂ) (hX : Measurable X) :
    ((uniformSchurPermutationMeasure n).prod P).map
      (fun p : Equiv.Perm (Fin n) × Ω => X p.2 ∘ p.1.symm) =
        symmetrizeSchurMeasure (P.map X) := by
  have hpair : Measurable (fun p : Equiv.Perm (Fin n) × Ω => (p.1, X p.2)) :=
    measurable_fst.prodMk (hX.comp measurable_snd)
  have hp : ((uniformSchurPermutationMeasure n).prod P).map
      (fun p : Equiv.Perm (Fin n) × Ω => (p.1, X p.2)) =
      (uniformSchurPermutationMeasure n).prod (P.map X) := by
    have h := (Measure.map_prod_map (uniformSchurPermutationMeasure n) P measurable_id hX).symm
    have he : Prod.map id X = (fun p : Equiv.Perm (Fin n) × Ω => (p.1, X p.2)) := rfl
    rw [he, Measure.map_id] at h
    exact h
  calc
    _ = (((uniformSchurPermutationMeasure n).prod P).map
      (fun p : Equiv.Perm (Fin n) × Ω => (p.1, X p.2))).map schurUniformPermutationSample :=
        (Measure.map_map (measurable_schurUniformPermutationSample n) hpair).symm
    _ = _ := by rw [hp, map_uniformSchurPermutation_prod]

/-- Concrete actual product-sampling adapter for a computed ordered eigenvalue tuple law. -/
theorem map_uniformSchurPermutation_orderedTuple {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (N : Size) (c : ℂ)
    (X : Ω → Fin (N : ℕ) → ℂ) (hX : Measurable X)
    (hlaw : P.map X = orderedEllipticPolynomialEnsemble N c) :
    ((uniformSchurPermutationMeasure (N : ℕ)).prod P).map
      (fun p : Equiv.Perm (Fin (N : ℕ)) × Ω => X p.2 ∘ p.1.symm) =
        ellipticPolynomialEnsemble N c := by
  rw [map_uniformSchurPermutation_randomTuple P X hX, hlaw,
    symmetrize_orderedEllipticPolynomialEnsemble]

end HeatFlow
