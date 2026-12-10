module

public import OV.WeylReverseChart

/-! # One-step spectral integral of a Hermitian border -/

@[expose] public section

set_option maxHeartbeats 200000


open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital

noncomputable def snocMeasurableEquiv (N : ℕ) : ((Fin N → ℝ) × ℝ) ≃ᵐ (Fin (N + 1) → ℝ) :=
  (MeasurableEquiv.prodComm : ((Fin N → ℝ) × ℝ) ≃ᵐ ℝ × (Fin N → ℝ)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).symm

theorem snocMeasurableEquiv_apply (N : ℕ) (p : (Fin N → ℝ) × ℝ) :
    snocMeasurableEquiv N p = Fin.snoc p.1 p.2 := by
  funext j
  induction j using Fin.lastCases <;> simp [snocMeasurableEquiv, MeasurableEquiv.piFinSuccAbove] <;> rfl

theorem snocMeasurableEquiv_volume (N : ℕ) : MeasurePreserving (snocMeasurableEquiv N)
    ((volume : Measure (Fin N → ℝ)).prod (volume : Measure ℝ)) volume :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).symm).comp
    (Measure.measurePreserving_swap)

theorem lintegral_snoc_positive (N : ℕ) (g : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ r in HuaDomain N, g r = ∫⁻ v in {v : Fin N → ℝ | ∀ i, 0 < v i}, ∫⁻ t : ℝ, g (Fin.snoc v t) := by
  have hs : MeasurableSet (HuaDomain N) := by
    simp only [HuaDomain, ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i.castSucc))
  have he := (snocMeasurableEquiv_volume N).lintegral_comp_emb
    (snocMeasurableEquiv N).measurableEmbedding ((HuaDomain N).indicator g)
  rw [lintegral_indicator hs] at he
  rw [← he]
  have hp : MeasurableSet {v : Fin N → ℝ | ∀ i, 0 < v i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
  have hf : (fun p : (Fin N → ℝ) × ℝ => (HuaDomain N).indicator g (snocMeasurableEquiv N p)) =
      ({v : Fin N → ℝ | ∀ i, 0 < v i} ×ˢ Set.univ).indicator (fun p => g (Fin.snoc p.1 p.2)) := by
    funext p
    rw [snocMeasurableEquiv_apply]
    by_cases h : ∀ i, 0 < p.1 i <;> simp [Set.indicator, HuaDomain, h]
  have hsnoc : Measurable (fun p : (Fin N → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (N + 1) → ℝ)) := by
    apply Measurable.of_eval
    intro j
    induction j using Fin.lastCases <;> simp only [Fin.snoc_castSucc, Fin.snoc_last] <;> fun_prop
  rw [hf, lintegral_indicator (hp.prod MeasurableSet.univ), setLIntegral_prod]
  · simp only [Measure.restrict_univ]
  · exact (hg.comp hsnoc).aemeasurable

theorem lintegral_snoc_pullback (N : ℕ) (g : ((Fin N → ℝ) × ℝ) → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ r in HuaDomain N, g ((fun i => r i.castSucc), r (Fin.last N)) =
      ∫⁻ r in {r : Fin N → ℝ | ∀ i, 0 < r i}, ∫⁻ t : ℝ, g (r,t) := by
  have hp : Measurable (fun r : Fin (N + 1) → ℝ =>
      ((fun i : Fin N => r i.castSucc), r (Fin.last N))) :=
    (Measurable.of_eval (fun i : Fin N => measurable_pi_apply i.castSucc)).prodMk
      (measurable_pi_apply (Fin.last N))
  rw [lintegral_snoc_positive N (fun r => g ((fun i => r i.castSucc), r (Fin.last N))) (hg.comp hp)]
  apply setLIntegral_congr_fun (by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i)))
  intro r _
  apply lintegral_congr
  intro t
  have he : (fun i : Fin N => (Fin.snoc r t : Fin (N + 1) → ℝ) i.castSucc) = r := by
    funext i
    simp only [Fin.snoc_castSucc]
  rw [he, Fin.snoc_last]

theorem lintegral_radialBorder_coordinates {N : ℕ} (x : Tuple N)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ r in HuaDomain N,
      f (eigenvalues (radialBorder x (fun i => r i.castSucc) (r (Fin.last N)))).x =
    ∫⁻ r in {r : Fin N → ℝ | ∀ i, 0 < r i}, ∫⁻ t : ℝ,
      f (eigenvalues (radialBorder x r t)).x := by
  exact lintegral_snoc_pullback N _
    (hf.comp (Tuple.measurable_x.comp ((measurable_eigenvalues (N + 1)).comp
      (continuous_radialBorder N x).measurable)))

theorem lintegral_border_diagonal_radial {N : ℕ} (x : Tuple N)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian (diagonal x) v t)).x =
      (ENNReal.ofReal Real.pi)^N * ∫⁻ r in HuaDomain N,
        f (eigenvalues (radialBorder x (fun i => r i.castSucc) (r (Fin.last N)))).x := by
  have hg : Measurable (fun p : (Fin N → ℝ) × ℝ => f (eigenvalues (radialBorder x p.1 p.2)).x) :=
    hf.comp (Tuple.measurable_x.comp ((measurable_eigenvalues (N + 1)).comp (continuous_radialBorder N x).measurable))
  have hG : Measurable (fun r : Fin N → ℝ => ∫⁻ t : ℝ, f (eigenvalues (radialBorder x r t)).x) := hg.lintegral_prod_right
  calc
    _ = ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (radialBorder x (fun i => ‖v i‖^2) t)).x := by
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro t
      rw [eigenvalues_border_radial]
    _ = ∫⁻ r, (∫⁻ t : ℝ, f (eigenvalues (radialBorder x r t)).x)
        ∂(volume : Measure (Fin N → ℂ)).map (fun v : Fin N → ℂ => fun i => ‖v i‖^2) :=
      (lintegral_map hG (by fun_prop)).symm
    _ = (ENNReal.ofReal Real.pi)^N *
        ∫⁻ r in {r : Fin N → ℝ | ∀ i, 0 < r i}, ∫⁻ t : ℝ,
          f (eigenvalues (radialBorder x r t)).x := by
      rw [complex_squaredRadii_volume_explicit, lintegral_smul_measure, smul_eq_mul]
    _ = _ := by rw [lintegral_radialBorder_coordinates x f hf]

/-- The exact one-step Weyl integral at a fixed simple lower spectrum. -/
theorem lintegral_border_diagonal {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (f : (Fin (N + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian (diagonal x) v t)).x =
      (ENNReal.ofReal Real.pi)^N * ∫⁻ y in UpperGapCoordinates x,
        ENNReal.ofReal (|(Matrix.vandermonde y).det| / |(Matrix.vandermonde x.x).det|) * f y := by
  rw [lintegral_border_diagonal_radial x f hf, lintegral_reverseRootMap x hx]
  congr 1
  apply setLIntegral_congr_fun (isOpen_upperGapCoordinates x).measurableSet
  intro y hy
  dsimp only
  rw [radialBorder_reverseRootMap x hx y hy]

end OV.MatrixModel
