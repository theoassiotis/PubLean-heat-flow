module

public import HeatFlow.SchurOrderedMatrixLaw
public import HeatFlow.SchurLexicographicChamber
public import HeatFlow.SchurUniformPermutation

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace HeatFlow

/-- The selected tuple has the right multiplicities and lexicographic order
on every simple-spectrum matrix, and the exact ordered elliptic law. -/
theorem exists_measurable_ellipticOrderedEigenvalues (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    ∃ e : Mat N → (Fin (N : ℕ) → ℂ), Measurable e ∧
      (∀ A : Mat N, A.charpoly.roots.Nodup →
        e A ∈ strictlyOrderedSchurSpectrum (N : ℕ) ∧
          A.charpoly.roots = Finset.univ.val.map (e A)) ∧
      (finiteEllipticGaussianLaw N 1 c).map e = orderedEllipticPolynomialEnsemble N c := by
  obtain ⟨e, hm, hr, hl⟩ := exists_measurable_ordered_eigenvalues_map_eq_normalized_ensemble N c hc
    (strictlyOrderedSchurSpectrum_schurOrderedChamber (N : ℕ))
  refine ⟨e, hm, hr, ?_⟩
  rw [hl, ellipticPolynomialEnsemble_ordered_chamber_mass N c hc, inv_inv]
  rfl

/-- Literal ordered roots and their computed law on any space carrying the contract. -/
theorem EllipticGaussian.exists_orderedEigenvalueLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1) :
    ∃ e : Ω → (Fin (N : ℕ) → ℂ), Measurable e ∧
      (∀ᵐ ω ∂P, e ω ∈ strictlyOrderedSchurSpectrum (N : ℕ) ∧
        (A ω).charpoly.roots = Finset.univ.val.map (e ω)) ∧
      P.map e = orderedEllipticPolynomialEnsemble N c := by
  obtain ⟨e, hm, hr, hl⟩ := exists_measurable_ellipticOrderedEigenvalues N c hc
  have hsimple : ∀ᵐ ω ∂P, (A ω).charpoly.roots.Nodup := by
    apply ae_of_ae_map (p := fun M : Mat N => M.charpoly.roots.Nodup) hA.measurable.aemeasurable
    rw [hA.map_eq_finiteEllipticGaussianLaw]
    exact ae_charpoly_roots_nodup_finiteEllipticGaussianLaw N 1 c hc
  refine ⟨e ∘ A, hm.comp hA.measurable, hsimple.mono (fun ω hω => hr (A ω) hω), ?_⟩
  rw [← Measure.map_map hm hA.measurable, hA.map_eq_finiteEllipticGaussianLaw, hl]

/-- Lemma 3.1 expressed by the finite uniform mixture of eigenvalue pushforwards. -/
theorem EllipticGaussian.exists_uniformlyOrderedEigenvalueLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1) :
    ∃ e : Ω → (Fin (N : ℕ) → ℂ), Measurable e ∧
      (∀ᵐ ω ∂P, e ω ∈ strictlyOrderedSchurSpectrum (N : ℕ) ∧
        (A ω).charpoly.roots = Finset.univ.val.map (e ω)) ∧
      ((N : ℕ).factorial : ℝ≥0∞)⁻¹ •
        (∑ s : Equiv.Perm (Fin (N : ℕ)), P.map (fun ω => e ω ∘ s.symm)) =
      ellipticPolynomialEnsemble N c := by
  obtain ⟨e, hm, hr, hl⟩ := hA.exists_orderedEigenvalueLaw hc
  exact ⟨e, hm, hr, ellipticEnsemble_of_ordered_tuple P N c e hm hl⟩

/-- The eigenvalue law in Lemma 3.1, realized by independently sampling an
actual uniform finite permutation and applying it to the measurable ordered roots. -/
theorem EllipticGaussian.exists_eigenvalueLaw_uniformPermutation_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {c : ℂ} {A : Ω → Mat N}
    (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1) :
    ∃ e : Ω → (Fin (N : ℕ) → ℂ), Measurable e ∧
      (∀ᵐ p ∂((uniformSchurPermutationMeasure (N : ℕ)).prod P),
        (A p.2).charpoly.roots = Finset.univ.val.map (e p.2 ∘ p.1.symm)) ∧
      ((uniformSchurPermutationMeasure (N : ℕ)).prod P).map
        (fun p : Equiv.Perm (Fin (N : ℕ)) × Ω => e p.2 ∘ p.1.symm) =
      ellipticPolynomialEnsemble N c := by
  obtain ⟨e, hm, hr, hl⟩ := hA.exists_orderedEigenvalueLaw hc
  let _ : IsProbabilityMeasure (P.map A) :=
    hA.map_eq_finiteEllipticGaussianLaw.symm ▸
      finiteEllipticGaussianLaw_probability N 1 c
  let _ : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map hA.measurable.aemeasurable
  refine ⟨e, hm, ?_, map_uniformSchurPermutation_orderedTuple P N c e hm hl⟩
  have hh := (Measure.quasiMeasurePreserving_snd
    (μ := uniformSchurPermutationMeasure (N : ℕ)) (ν := P)).ae hr
  filter_upwards [hh] with p hp
  refine hp.2.trans ?_
  simp only [Fin.univ_val_map]
  exact (schurUniformPermutationSample_roots (p.1, e p.2)).symm

end HeatFlow
