module

public import OV.HaarGaussianWeights

/-! # Reduction of Haar/Dirichlet identification to Gaussian squared coordinates

The Gamma variables in the probability identity have rate one: real and imaginary Gaussian
coordinates have variance one, so the Gamma coordinate is |Z|^2/2.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Finset Set WithLp

namespace OV.MatrixModel

noncomputable def halfSquaredCoordinates {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) : Fin N → ℝ :=
  fun i => ‖v i‖ ^ 2 / 2

theorem measurable_halfSquaredCoordinates (N : ℕ) : Measurable (@halfSquaredCoordinates N) :=
  Measurable.of_eval (fun i => (((PiLp.continuous_apply 2 _ i).norm.pow 2).div_const 2).measurable)

theorem squared_normalizedVector {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    squaredCoordinates (normalizedVector v) i = ‖v i‖ ^ 2 / ‖v‖ ^ 2 := by
  simp only [squaredCoordinates, normalizedVector, PiLp.smul_apply, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow, div_eq_mul_inv]
  ring

theorem squared_normalizedVector_eq_gammaNormalization {N : ℕ}
    (v : EuclideanSpace ℂ (Fin (N + 1))) (hv : ∀ i, v i ≠ 0) :
    squaredCoordinates (normalizedVector v) = (Orbital.normalizeGammaVector (halfSquaredCoordinates v)).val := by
  have hp : ∀ i, 0 < halfSquaredCoordinates v i := by
    intro i
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (hv i))) (by norm_num)
  have hv0 : v ≠ 0 := by
    intro h
    exact hv 0 (by rw [h]; rfl)
  rw [Orbital.normalizeGammaVector_of_pos hp]
  funext i
  rw [squared_normalizedVector]
  change ‖v i‖ ^ 2 / ‖v‖ ^ 2 = (‖v i‖ ^ 2 / 2) / (∑ j, ‖v j‖ ^ 2 / 2)
  rw [← sum_div, ← EuclideanSpace.norm_sq_eq]
  field_simp

/-- The Gaussian identity includes independence of all
the squared coordinates, rather than just their individual marginal laws. -/
def GaussianSquaredGamma : Prop := ∀ N,
  (stdGaussian (EuclideanSpace ℂ (Fin (N + 1)))).map halfSquaredCoordinates = Orbital.gammaVector N 1

theorem normalizedGaussian_sq_of_gaussianSquaredGamma (hG : GaussianSquaredGamma) (N : ℕ) :
    (normalizedGaussian (N + 1)).map squaredCoordinates =
      (Orbital.symmetricDirichlet N 1).map Subtype.val := by
  have hpos : MeasurableSet {u : Fin (N + 1) → ℝ | ∀ i, 0 < u i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
  have hp : ∀ᵐ v ∂stdGaussian (EuclideanSpace ℂ (Fin (N + 1))),
      ∀ i, 0 < halfSquaredCoordinates v i := by
    have ha : ∀ᵐ u ∂(stdGaussian (EuclideanSpace ℂ (Fin (N + 1)))).map halfSquaredCoordinates,
        ∀ i, 0 < u i := by
      rw [hG N]
      exact Orbital.gammaVector_ae_pos N zero_lt_one
    exact (ae_map_iff (measurable_halfSquaredCoordinates _).aemeasurable hpos).mp ha
  rw [normalizedGaussian, Measure.map_map (measurable_squaredCoordinates _) (measurable_normalizedVector _),
    Orbital.symmetricDirichlet, Measure.map_map measurable_subtype_coe (Orbital.measurable_normalizeGammaVector _),
    ← hG N, Measure.map_map
      (measurable_subtype_coe.comp (Orbital.measurable_normalizeGammaVector _))
      (measurable_halfSquaredCoordinates _)]
  apply Measure.map_congr
  filter_upwards [hp] with v hv
  apply squared_normalizedVector_eq_gammaNormalization
  intro i hi
  have h := hv i
  simp only [halfSquaredCoordinates, hi, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at h
  exact lt_irrefl _ h

theorem haarRowDirichlet_of_gaussianSquaredGamma (hG : GaussianSquaredGamma) : HaarRowDirichlet := by
  intro N
  have hs : MeasurableSet {d : Fin (N + 1) → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j, d j = 1} := by
    change MeasurableSet ({d : Fin (N + 1) → ℝ | ∀ j, 0 ≤ d j} ∩ {d | ∑ j, d j = 1})
    apply MeasurableSet.inter
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun j => measurableSet_le measurable_const (measurable_pi_apply j))
    · exact (isClosed_eq (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const).measurableSet
  have he : MeasurableEmbedding (Subtype.val : Orbital.Weights N → Fin (N + 1) → ℝ) :=
    MeasurableEmbedding.subtype_coe hs
  apply he.map_injective
  rw [Measure.map_map measurable_subtype_coe (measurable_rowWeights N (Fin.last N))]
  exact (haar_row_sq_eq_normalizedGaussian N (Fin.last N)).trans
    (normalizedGaussian_sq_of_gaussianSquaredGamma hG N)

end OV.MatrixModel
