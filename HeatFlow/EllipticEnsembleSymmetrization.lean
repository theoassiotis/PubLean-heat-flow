module

public import HeatFlow.SchurEigenvalueOrder

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace HeatFlow

/-- The chamber obtained by pulling the strict ordered chamber back by a permutation. -/
def schurPermutationChamber (n : ℕ) (s : Equiv.Perm (Fin n)) : Set (Fin n → ℂ) :=
  (fun x : Fin n → ℂ => x ∘ s) ⁻¹' strictlyOrderedSchurSpectrum n

theorem measurableSet_schurPermutationChamber (n : ℕ) (s : Equiv.Perm (Fin n)) :
    MeasurableSet (schurPermutationChamber n s) := by
  apply (measurableSet_strictlyOrderedSchurSpectrum n).preimage
  exact Measurable.of_eval (fun i => measurable_pi_apply (s i))

theorem pairwise_disjoint_schurPermutationChamber (n : ℕ) :
    Pairwise (fun s t => Disjoint (schurPermutationChamber n s) (schurPermutationChamber n t)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro x hxs hxt
  have hx : Function.Injective x := by
    intro i j hij
    have hki : Function.Injective (schurLexKey ∘ (x ∘ s)) := hxs.injective
    have he : s.symm i = s.symm j := by
      apply hki
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrArg schurLexKey hij
    exact s.symm.injective he
  exact hst ((existsUnique_schurSortingPermutation x hx).unique hxs hxt)

/-- Reconstruction of a symmetric simple-spectrum measure from its unnormalized ordered restriction. -/
theorem sum_map_restrict_orderedSchurSpectrum {n : ℕ} (μ : Measure (Fin n → ℂ))
    (hperm : ∀ s : Equiv.Perm (Fin n), MeasurePreserving (fun x : Fin n → ℂ => x ∘ s) μ μ)
    (hsimple : ∀ᵐ x ∂μ, Function.Injective x) :
    (∑ s : Equiv.Perm (Fin n),
      (μ.restrict (strictlyOrderedSchurSpectrum n)).map (fun x : Fin n → ℂ => x ∘ s.symm)) = μ := by
  have hmap (s : Equiv.Perm (Fin n)) :
      (μ.restrict (strictlyOrderedSchurSpectrum n)).map (fun x : Fin n → ℂ => x ∘ s.symm) =
        μ.restrict (schurPermutationChamber n s) := by
    have he : (fun x : Fin n → ℂ => x ∘ s.symm) ⁻¹' schurPermutationChamber n s =
        strictlyOrderedSchurSpectrum n := by
      ext x
      simp only [schurPermutationChamber, Set.mem_preimage, Function.comp_assoc,
        Equiv.symm_comp_self, Function.comp_id]
    have h := Measure.restrict_map (μ := μ) (hperm s.symm).measurable
      (measurableSet_schurPermutationChamber n s)
    rw [(hperm s.symm).map_eq, he] at h
    exact h.symm
  simp_rw [hmap]
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion
    (pairwise_disjoint_schurPermutationChamber n) (measurableSet_schurPermutationChamber n)]
  apply Measure.restrict_eq_self_of_ae_mem
  exact hsimple.mono fun x hx => Set.mem_iUnion.mpr
    ⟨schurSortingPermutation x, schurSortingPermutation_sorted x hx⟩

/-- Normalized restriction to the unique ordered chamber. -/
def orderedSchurMeasure {n : ℕ} (μ : Measure (Fin n → ℂ)) : Measure (Fin n → ℂ) :=
  (n.factorial : ℝ≥0∞) • μ.restrict (strictlyOrderedSchurSpectrum n)

/-- Independent uniform permutation, expressed as its exact finite mixture of pushforwards. -/
def symmetrizeSchurMeasure {n : ℕ} (ν : Measure (Fin n → ℂ)) : Measure (Fin n → ℂ) :=
  (n.factorial : ℝ≥0∞)⁻¹ • ∑ s : Equiv.Perm (Fin n),
    ν.map (fun x : Fin n → ℂ => x ∘ s.symm)

theorem orderedSchurMeasure_isProbabilityMeasure {n : ℕ} (μ : Measure (Fin n → ℂ))
    [IsProbabilityMeasure μ]
    (hperm : ∀ s : Equiv.Perm (Fin n), MeasurePreserving (fun x : Fin n → ℂ => x ∘ s) μ μ)
    (hsimple : ∀ᵐ x ∂μ, Function.Injective x) : IsProbabilityMeasure (orderedSchurMeasure μ) := by
  constructor
  simp only [orderedSchurMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul]
  rw [measure_strictlyOrderedSchurSpectrum μ hperm hsimple]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Nat.factorial_ne_zero n) (by simp)

/-- Uniformly permuting the normalized ordered restriction recovers the original law. -/
theorem symmetrize_orderedSchurMeasure {n : ℕ} (μ : Measure (Fin n → ℂ))
    (hperm : ∀ s : Equiv.Perm (Fin n), MeasurePreserving (fun x : Fin n → ℂ => x ∘ s) μ μ)
    (hsimple : ∀ᵐ x ∂μ, Function.Injective x) :
    symmetrizeSchurMeasure (orderedSchurMeasure μ) = μ := by
  unfold symmetrizeSchurMeasure orderedSchurMeasure
  simp_rw [Measure.map_smul _ (hperm _).measurable.aemeasurable]
  rw [← Finset.smul_sum, smul_smul,
    ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero n) (by simp), one_smul]
  exact sum_map_restrict_orderedSchurSpectrum μ hperm hsimple

/-- The actual ordered elliptic polynomial ensemble. -/
def orderedEllipticPolynomialEnsemble (N : Size) (c : ℂ) : Measure (Fin (N : ℕ) → ℂ) :=
  orderedSchurMeasure (ellipticPolynomialEnsemble N c)

theorem orderedEllipticPolynomialEnsemble_isProbabilityMeasure (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    IsProbabilityMeasure (orderedEllipticPolynomialEnsemble N c) := by
  let := ellipticPolynomialEnsemble_isProbabilityMeasure N c hc
  exact orderedSchurMeasure_isProbabilityMeasure _
    (ellipticPolynomialEnsemble_measurePreserving_perm N c)
    (ellipticPolynomialEnsemble_ae_injective N c)

/-- Probability-valued ordered law for a simple elliptic spectrum. -/
def orderedEllipticPolynomialEnsembleLaw (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    ProbabilityMeasure (Fin (N : ℕ) → ℂ) :=
  ⟨orderedEllipticPolynomialEnsemble N c, orderedEllipticPolynomialEnsemble_isProbabilityMeasure N c hc⟩

theorem symmetrize_orderedEllipticPolynomialEnsemble (N : Size) (c : ℂ) :
    symmetrizeSchurMeasure (orderedEllipticPolynomialEnsemble N c) = ellipticPolynomialEnsemble N c :=
  symmetrize_orderedSchurMeasure _ (ellipticPolynomialEnsemble_measurePreserving_perm N c)
    (ellipticPolynomialEnsemble_ae_injective N c)

/-- A measurable ordered eigenvalue tuple with the computed ordered law yields the full ensemble
under an independent uniform permutation. No matrix pushforward is assumed or hidden here. -/
theorem ellipticEnsemble_of_ordered_tuple {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Size) (c : ℂ) (X : Ω → Fin (N : ℕ) → ℂ) (hX : Measurable X)
    (hlaw : P.map X = orderedEllipticPolynomialEnsemble N c) :
    ((N : ℕ).factorial : ℝ≥0∞)⁻¹ • ∑ s : Equiv.Perm (Fin (N : ℕ)),
      P.map (fun ω => X ω ∘ s.symm) = ellipticPolynomialEnsemble N c := by
  have he (s : Equiv.Perm (Fin (N : ℕ))) :
      P.map (fun ω => X ω ∘ s.symm) =
        (orderedEllipticPolynomialEnsemble N c).map (fun x : Fin (N : ℕ) → ℂ => x ∘ s.symm) := by
    rw [← hlaw]
    exact (Measure.map_map (Measurable.of_eval (fun i => measurable_pi_apply (s.symm i))) hX).symm
  simp_rw [he]
  exact symmetrize_orderedEllipticPolynomialEnsemble N c

end HeatFlow
