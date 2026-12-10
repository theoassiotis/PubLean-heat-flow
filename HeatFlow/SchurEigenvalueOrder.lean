module

public import HeatFlow.EllipticEnsembleCorrelations
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace HeatFlow

/-- Explicit lexicographic key: first the real part, then the imaginary part. -/
def schurLexKey (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

theorem schurLexKey_injective : Function.Injective schurLexKey := by
  intro z w h
  have h' : (z.re, z.im) = (w.re, w.im) := h
  exact Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

/-- The Borel chamber used to label a simple Schur spectrum uniquely. -/
def strictlyOrderedSchurSpectrum (n : ℕ) : Set (Fin n → ℂ) :=
  {x | StrictMono (schurLexKey ∘ x)}

theorem mem_strictlyOrderedSchurSpectrum_iff {n : ℕ} (x : Fin n → ℂ) :
    x ∈ strictlyOrderedSchurSpectrum n ↔ ∀ i j, i < j →
      (x i).re < (x j).re ∨ ((x i).re = (x j).re ∧ (x i).im < (x j).im) := by
  simp only [strictlyOrderedSchurSpectrum, Set.mem_ofPred_eq, StrictMono, Function.comp_apply,
    schurLexKey, Prod.Lex.toLex_lt_toLex]

theorem measurableSet_strictlyOrderedSchurSpectrum (n : ℕ) :
    MeasurableSet (strictlyOrderedSchurSpectrum n) := by
  have he : strictlyOrderedSchurSpectrum n = {x | ∀ i j : Fin n, i < j →
      (x i).re < (x j).re ∨ ((x i).re = (x j).re ∧ (x i).im < (x j).im)} :=
    Set.ext (fun x => mem_strictlyOrderedSchurSpectrum_iff x)
  rw [he]
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro hij
  exact (measurableSet_lt (Complex.measurable_re.comp (measurable_pi_apply i))
      (Complex.measurable_re.comp (measurable_pi_apply j))).union
    ((measurableSet_eq_fun (Complex.measurable_re.comp (measurable_pi_apply i))
      (Complex.measurable_re.comp (measurable_pi_apply j))).inter
      (measurableSet_lt (Complex.measurable_im.comp (measurable_pi_apply i))
        (Complex.measurable_im.comp (measurable_pi_apply j))))

/-- The canonical sorting permutation uses only the explicit real/imaginary key. -/
def schurSortingPermutation {n : ℕ} (x : Fin n → ℂ) : Equiv.Perm (Fin n) :=
  Tuple.sort (schurLexKey ∘ x)

theorem schurSortingPermutation_sorted {n : ℕ} (x : Fin n → ℂ)
    (hx : Function.Injective x) :
    x ∘ schurSortingPermutation x ∈ strictlyOrderedSchurSpectrum n := by
  have hm := Tuple.monotone_sort (schurLexKey ∘ x)
  have hi := schurLexKey_injective.comp (hx.comp (schurSortingPermutation x).injective)
  exact hm.strictMono_of_injective hi

/-- Sorting is unique at every simple spectrum. -/
theorem existsUnique_schurSortingPermutation {n : ℕ} (x : Fin n → ℂ)
    (hx : Function.Injective x) :
    ∃! s : Equiv.Perm (Fin n), x ∘ s ∈ strictlyOrderedSchurSpectrum n := by
  refine ⟨schurSortingPermutation x, schurSortingPermutation_sorted x hx, ?_⟩
  intro s hs
  have he := Tuple.unique_monotone (f := schurLexKey ∘ x) hs.monotone
    (schurSortingPermutation_sorted x hx).monotone
  apply Equiv.ext
  intro i
  exact hx (schurLexKey_injective (congrFun he i))

/-- Two ordered labelings of a common tuple are identical. -/
theorem orderedSchurSpectrum_comp_perm_eq {n : ℕ} {x : Fin n → ℂ}
    (hx : x ∈ strictlyOrderedSchurSpectrum n) (s : Equiv.Perm (Fin n))
    (hs : x ∘ s ∈ strictlyOrderedSchurSpectrum n) : x ∘ s = x := by
  have he := Tuple.unique_monotone (f := schurLexKey ∘ x) (σ := s) (τ := Equiv.refl _)
    hs.monotone hx.monotone
  funext i
  exact schurLexKey_injective (congrFun he i)

/-- Sorted tuples with the same multiset of entries agree pointwise. -/
theorem orderedSchurSpectrum_eq_of_perm {n : ℕ} {x y : Fin n → ℂ}
    (hx : x ∈ strictlyOrderedSchurSpectrum n) (hy : y ∈ strictlyOrderedSchurSpectrum n)
    (hxy : List.Perm (List.ofFn x) (List.ofFn y)) : x = y := by
  have hp : List.Perm (List.ofFn (schurLexKey ∘ x)) (List.ofFn (schurLexKey ∘ y)) := by
    simpa only [List.map_ofFn] using hxy.map schurLexKey
  have he := hp.eq_of_pairwise' hx.monotone.sortedLE_ofFn.pairwise
    hy.monotone.sortedLE_ofFn.pairwise
  have he' := List.ofFn_injective he
  funext i
  exact schurLexKey_injective (congrFun he' i)

/-- The joint density is symmetric, including on repeated-particle configurations. -/
theorem ellipticEnsembleDensity_comp_perm (N : Size) (c : ℂ)
    (x : Fin (N : ℕ) → ℂ) (s : Equiv.Perm (Fin (N : ℕ))) :
    ellipticEnsembleDensity N (x ∘ s) = ellipticEnsembleDensity N x := by
  apply Complex.ofReal_injective
  rw [ellipticEnsembleDensity_eq_det_kernel N c, ellipticEnsembleDensity_eq_det_kernel N c]
  exact congrArg (fun z : ℂ => z / ((N : ℕ).factorial : ℂ))
    (kernelConfigurationDeterminant_comp_equiv (ellipticProjectionKernel N c) x s)

/-- An invariant density preserves a measure-preserving symmetry. -/
theorem measurePreserving_withDensity_of_invariant {E : Type*} [MeasurableSpace E]
    {μ : Measure E} (T : E → E) (hT : MeasurePreserving T μ μ)
    (d : E → ℝ≥0∞) (hd : Measurable d) (hi : ∀ x, d (T x) = d x) :
    MeasurePreserving T (μ.withDensity d) (μ.withDensity d) where
  measurable := hT.measurable
  map_eq := by
    ext s hs
    rw [Measure.map_apply hT.measurable hs,
      withDensity_apply d (hT.measurable hs), withDensity_apply d hs]
    calc
      ∫⁻ x in T ⁻¹' s, d x ∂μ = ∫⁻ x in T ⁻¹' s, d (T x) ∂μ := by simp_rw [hi]
      _ = _ := hT.setLIntegral_comp_preimage hs hd

/-- The scalar-product reference is invariant under every particle permutation. -/
theorem ellipticParticleProduct_measurePreserving_perm (N : Size) (c : ℂ)
    (s : Equiv.Perm (Fin (N : ℕ))) :
    MeasurePreserving (fun x : Fin (N : ℕ) → ℂ => x ∘ s)
      (ellipticParticleProduct N c) (ellipticParticleProduct N c) := by
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin (N : ℕ) => ℂ) s.symm :
      (Fin (N : ℕ) → ℂ) → (Fin (N : ℕ) → ℂ)) = (fun x => x ∘ s) := by
    funext x i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have h := measurePreserving_piCongrLeft (fun _ : Fin (N : ℕ) => ellipticParticleReference N c) s.symm
  rw [he] at h
  exact h

/-- Exact permutation invariance of the actual normalized polynomial ensemble law. -/
theorem ellipticPolynomialEnsemble_measurePreserving_perm (N : Size) (c : ℂ)
    (s : Equiv.Perm (Fin (N : ℕ))) :
    MeasurePreserving (fun x : Fin (N : ℕ) → ℂ => x ∘ s)
      (ellipticPolynomialEnsemble N c) (ellipticPolynomialEnsemble N c) := by
  apply measurePreserving_withDensity_of_invariant _
    (ellipticParticleProduct_measurePreserving_perm N c s)
  · exact ENNReal.measurable_ofReal.comp (continuous_ellipticEnsembleDensity N).measurable
  · intro x
    rw [ellipticEnsembleDensity_comp_perm N c x s]

/-- Repeated particles have zero ensemble density pointwise. -/
theorem ellipticEnsembleDensity_eq_zero_of_not_injective (N : Size)
    {x : Fin (N : ℕ) → ℂ} (hx : ¬Function.Injective x) : ellipticEnsembleDensity N x = 0 := by
  have hd : (Matrix.vandermonde x).det = 0 := by
    exact not_not.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hx)
  simp [ellipticEnsembleDensity, hd]

/-- The constructed ensemble has a simple spectrum almost everywhere, directly from its density. -/
theorem ellipticPolynomialEnsemble_ae_injective (N : Size) (c : ℂ) :
    ∀ᵐ x ∂ellipticPolynomialEnsemble N c, Function.Injective x := by
  unfold ellipticPolynomialEnsemble
  apply (ae_withDensity_iff (f := fun z => ENNReal.ofReal (ellipticEnsembleDensity N z))
    (ENNReal.measurable_ofReal.comp (continuous_ellipticEnsembleDensity N).measurable)).2
  apply ae_of_all
  intro x hx
  by_contra hn
  exact hx (by rw [ellipticEnsembleDensity_eq_zero_of_not_injective N hn, ENNReal.ofReal_zero])

/-- The sorted chamber has mass 1/n! for every permutation-invariant simple-spectrum law. -/
theorem measure_strictlyOrderedSchurSpectrum {n : ℕ} (μ : Measure (Fin n → ℂ))
    [IsProbabilityMeasure μ]
    (hperm : ∀ s : Equiv.Perm (Fin n), MeasurePreserving (fun x : Fin n → ℂ => x ∘ s) μ μ)
    (hsimple : ∀ᵐ x ∂μ, Function.Injective x) :
    μ (strictlyOrderedSchurSpectrum n) = (n.factorial : ℝ≥0∞)⁻¹ := by
  let C : Equiv.Perm (Fin n) → Set (Fin n → ℂ) :=
    fun s => (fun x : Fin n → ℂ => x ∘ s) ⁻¹' strictlyOrderedSchurSpectrum n
  have hC : ∀ s, MeasurableSet (C s) := fun s =>
    (hperm s).measurable (measurableSet_strictlyOrderedSchurSpectrum n)
  have hdis : Pairwise (fun s t => Disjoint (C s) (C t)) := by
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
  have hu : ∀ᵐ x ∂μ, x ∈ ⋃ s, C s := hsimple.mono fun x hx => by
    exact Set.mem_iUnion.mpr ⟨schurSortingPermutation x, schurSortingPermutation_sorted x hx⟩
  have hm : μ (⋃ s, C s) = 1 := by
    calc
      μ (⋃ s, C s) = μ Set.univ := measure_congr (by
        filter_upwards [hu] with x hx
        simp only [Set.mem_univ, hx])
      _ = 1 := measure_univ
  rw [measure_iUnion hdis hC, tsum_fintype] at hm
  have hsame (s : Equiv.Perm (Fin n)) : μ (C s) = μ (strictlyOrderedSchurSpectrum n) :=
    (hperm s).measure_preimage (measurableSet_strictlyOrderedSchurSpectrum n).nullMeasurableSet
  simp_rw [hsame] at hm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hm
  have hi := congrArg (fun z : ℝ≥0∞ => (n.factorial : ℝ≥0∞)⁻¹ * z) hm
  have h0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have ht : (n.factorial : ℝ≥0∞) ≠ ∞ := by simp
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul, mul_one] using hi

/-- Exact chamber mass for the actual normalized elliptic polynomial ensemble. -/
theorem ellipticPolynomialEnsemble_ordered_chamber_mass (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    ellipticPolynomialEnsemble N c (strictlyOrderedSchurSpectrum (N : ℕ)) =
      ((N : ℕ).factorial : ℝ≥0∞)⁻¹ := by
  let := ellipticPolynomialEnsemble_isProbabilityMeasure N c hc
  exact measure_strictlyOrderedSchurSpectrum (ellipticPolynomialEnsemble N c)
    (ellipticPolynomialEnsemble_measurePreserving_perm N c)
    (ellipticPolynomialEnsemble_ae_injective N c)

end HeatFlow
