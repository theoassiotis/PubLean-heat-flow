module

public import HeatFlow.SchurAtlasMeasure
public import HeatFlow.SchurChartImages
public import HeatFlow.SchurChartWeights

@[expose] public section
noncomputable section

open MeasureTheory Set Polynomial
open scoped ENNReal Function Matrix.Norms.L2Operator

namespace HeatFlow

/-- The actual strict elliptic matrix law, restricted to a fixed ordering of
its eigenvalues, is the normalized restriction of the polynomial ensemble. -/
theorem exists_measurable_ordered_eigenvalues_map_eq_normalized_ensemble (N : Size)
    (c : ℂ) (hc : ‖c‖ < 1) {D : Set (Fin (N : ℕ) → ℂ)} (hD : SchurOrderedChamber D) :
    ∃ e : Mat N → (Fin (N : ℕ) → ℂ), Measurable e ∧
      (∀ A : Mat N, A.charpoly.roots.Nodup →
        e A ∈ D ∧ A.charpoly.roots = Finset.univ.val.map (e A)) ∧
      (finiteEllipticGaussianLaw N 1 c).map e =
        (ellipticPolynomialEnsemble N c D)⁻¹ • (ellipticPolynomialEnsemble N c).restrict D := by
  obtain ⟨atlas⟩ := exists_finiteSchurChamberAtlas hD
  let S := SchurCoordinates (N : ℕ)
  let B := atlas.angular
  let Q := atlas.frames
  let domain (i : Fin atlas.count) := B i ×ˢ schurChamberUpperDomain D
  let chart (i : Fin atlas.count) : domain i → S := (domain i).domRestrict
    (schurExponentialCoordinateMap (Q i))
  let piece (i : Fin atlas.count) := schurExponentialCoordinateMap (Q i) '' domain i
  have hpiece (i) : range (chart i) = piece i := range_domRestrict _ _
  have hembed (i) : MeasurableEmbedding (chart i) := atlas.measurableEmbedding i
  let value (i : Fin atlas.count) (p : domain i) := schurUpperDiagonalCoordinates p.val.2
  have hvalue (i) : Measurable (value i) :=
    continuous_schurUpperDiagonalCoordinates.measurable.comp
      (measurable_snd.comp measurable_subtype_coe)
  have hdisj : Pairwise (Disjoint on piece) := atlas.images_disjoint
  have hrange : Pairwise (Disjoint on fun i => range (chart i)) := by
    simpa only [hpiece] using hdisj
  obtain ⟨e, he, heval⟩ := exists_measurable_of_disjoint_chart_ranges hembed hrange 0 hvalue
  let toSplit := schurMatrixMeasurableEquiv N
  let μ := (finiteEllipticGaussianLaw N 1 c).map toSplit
  let ν := (ellipticPolynomialEnsemble N c).restrict D
  have hcoverage : ∀ᵐ x ∂μ, x ∈ ⋃ i, piece i := by
    rw [show (⋃ i, piece i) = {z | (schurMatrixCoordinates.symm z).charpoly.roots.Nodup}
      from atlas.images_cover]
    exact ae_schurMatrixMeasurableEquiv_charpoly_roots_nodup N 1 c hc
  let a (i : Fin atlas.count) :=
    (∫⁻ k in B i, ENNReal.ofReal (schurAngularJacobian k)) *
      ENNReal.ofReal (((N : ℝ) / (Real.pi * (1 : ℝ))) ^ (N : ℕ).choose 2) *
      ENNReal.ofReal (ellipticEnsembleNormalization N)
  have hnormalize : μ.map e = (ν univ)⁻¹ • ν := by
    apply map_eq_normalize_of_chart_lintegral atlas.image_measurable hdisj hcoverage a he
    intro i f hf
    have hdom : schurChartProductDomain (B i) D = domain i := by
      ext p
      simp only [schurChartProductDomain, schurChamberUpperDomain, Set.mem_prod,
        Set.mem_preimage, Set.mem_ofPred_eq, schurUpperDiagonalCoordinates_eq_entries, domain]
    have hi : InjOn (schurExponentialCoordinateMap (Q i)) (schurChartProductDomain (B i) D) := by
      rw [hdom]
      exact atlas.image_injective i
    have hg (p) (hp : p ∈ schurChartProductDomain (B i) D) :
        (f ∘ e) (schurExponentialCoordinateMap (Q i) p) = f (schurUpperDiagonalCoordinates p.2) :=
      congrArg f (heval i ⟨p, hdom ▸ hp⟩)
    have hh := lintegral_actualMatrixLaw_schurChart N 1 c hc (Q i) (B i) D
      (atlas.angular_measurable i) hD.measurable hi (f ∘ e) (hf.comp he) f hf hg
    rw [hdom, lintegral_schurDiagonalEllipticWeight_eq_ensemble N c hc D hD.measurable f hf] at hh
    simpa only [piece, μ, ν, a, Function.comp_apply, mul_assoc] using hh
  refine ⟨e ∘ toSplit, he.comp toSplit.measurable, ?_, ?_⟩
  · intro A hA
    let x := toSplit A
    have hx : x ∈ ⋃ i, piece i := by
      rw [show (⋃ i, piece i) = {z | (schurMatrixCoordinates.symm z).charpoly.roots.Nodup}
        from atlas.images_cover]
      change (toSplit.symm (toSplit A)).charpoly.roots.Nodup
      simpa only [MeasurableEquiv.symm_apply_apply] using hA
    obtain ⟨i, p, hp, heq⟩ := mem_iUnion.mp hx
    have hf : e x = schurUpperDiagonalCoordinates p.2 :=
      heq ▸ heval i ⟨p, hp⟩
    change e x ∈ D ∧ A.charpoly.roots = Finset.univ.val.map (e x)
    rw [hf, schurUpperDiagonalCoordinates_eq_entries]
    refine ⟨hp.2, ?_⟩
    have hroots := (schurCoordinateCertificate (Q i) p).roots_eq
    change (schurMatrixCoordinates.symm (schurExponentialCoordinateMap (Q i) p)).charpoly.roots =
      Finset.univ.val.map (fun j => schurUpperOfCoordinates p.2 j j) at hroots
    rw [heq] at hroots
    have hback : schurMatrixCoordinates.symm x = A := toSplit.symm_apply_apply A
    rwa [hback] at hroots
  · rw [← Measure.map_map he toSplit.measurable]
    change μ.map e = _
    rw [hnormalize]
    simp only [ν, Measure.restrict_apply_univ]

end HeatFlow
