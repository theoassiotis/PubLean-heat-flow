module

public import HeatFlow.EllipticPolynomialEnsemble
public import OV.FinitePiDensity

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace HeatFlow

/-- The exact normalized planar scalar density in Lemma 3.1, variance one and size N. -/
def ellipticParticleLebesgueDensity (N : Size) (c z : ℂ) : ℝ :=
  ((N : ℕ) : ℝ) / (Real.pi * Real.sqrt (1 - ‖c‖ ^ 2)) *
    Real.exp (-((N : ℕ) : ℝ) * (‖z‖ ^ 2 - (star c * z ^ 2).re) / (1 - ‖c‖ ^ 2))

theorem ellipticParticleLebesgueDensity_nonneg (N : Size) (c z : ℂ) :
    0 ≤ ellipticParticleLebesgueDensity N c z := by
  unfold ellipticParticleLebesgueDensity
  positivity

theorem continuous_ellipticParticleLebesgueDensity (N : Size) (c : ℂ) :
    Continuous (ellipticParticleLebesgueDensity N c) := by
  unfold ellipticParticleLebesgueDensity
  fun_prop

/-- The scalar reference probability is exactly the strict-domain planar density. -/
theorem ellipticParticleReference_eq_withDensity (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    ellipticParticleReference N c = (volume : Measure ℂ).withDensity
      (fun z => ENNReal.ofReal (ellipticParticleLebesgueDensity N c z)) := by
  simpa [ellipticParticleReference, ellipticParticleLebesgueDensity] using
    ellipticScalarGaussian_translate_density_variance N 1 c 0 hc

theorem lintegral_ellipticParticleLebesgueDensity (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    (∫⁻ z : ℂ, ENNReal.ofReal (ellipticParticleLebesgueDensity N c z)) = 1 := by
  have hm : ellipticParticleReference N c Set.univ = 1 := measure_univ
  rw [ellipticParticleReference_eq_withDensity N c hc, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hm
  exact hm

theorem integrable_ellipticParticleLebesgueDensity (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    Integrable (ellipticParticleLebesgueDensity N c) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (continuous_ellipticParticleLebesgueDensity N c).aestronglyMeasurable
    (Filter.Eventually.of_forall (ellipticParticleLebesgueDensity_nonneg N c))).mp
  rw [lintegral_ellipticParticleLebesgueDensity N c hc]
  exact ENNReal.one_ne_top

/-- The actual independent reference coordinates have the product Lebesgue density. -/
theorem ellipticParticleProduct_eq_withDensity (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    ellipticParticleProduct N c = (volume : Measure (Fin (N : ℕ) → ℂ)).withDensity
      (fun z => ENNReal.ofReal (∏ i, ellipticParticleLebesgueDensity N c (z i))) := by
  unfold ellipticParticleProduct
  simp_rw [ellipticParticleReference_eq_withDensity N c hc]
  exact OV.finitePi_withDensity (fun _ : Fin (N : ℕ) => (volume : Measure ℂ))
    (fun _ => ellipticParticleLebesgueDensity N c)
    (fun _ => integrable_ellipticParticleLebesgueDensity N c hc)
    (fun _ => ellipticParticleLebesgueDensity_nonneg N c)

/-- The complete normalized particle density relative to product planar Lebesgue volume. -/
def ellipticEnsembleLebesgueDensity (N : Size) (c : ℂ) (z : Fin (N : ℕ) → ℂ) : ℝ :=
  ellipticEnsembleDensity N z * ∏ i, ellipticParticleLebesgueDensity N c (z i)

theorem continuous_ellipticEnsembleDensity (N : Size) : Continuous (ellipticEnsembleDensity N) := by
  have hv : Continuous (fun z : Fin (N : ℕ) → ℂ => Matrix.vandermonde z) :=
    continuous_matrix fun i j => by simp only [Matrix.vandermonde_apply]; fun_prop
  exact (hv.matrix_det.norm.pow 2).div_const _

theorem continuous_ellipticEnsembleLebesgueDensity (N : Size) (c : ℂ) :
    Continuous (ellipticEnsembleLebesgueDensity N c) := by
  unfold ellipticEnsembleLebesgueDensity
  exact (continuous_ellipticEnsembleDensity N).mul
    (continuous_finsetProd _ fun i hi => (continuous_ellipticParticleLebesgueDensity N c).comp (continuous_apply i))

theorem ellipticEnsembleLebesgueDensity_nonneg (N : Size) (c : ℂ) (z : Fin (N : ℕ) → ℂ) :
    0 ≤ ellipticEnsembleLebesgueDensity N c z :=
  mul_nonneg (ellipticEnsembleDensity_nonneg N z)
    (Finset.prod_nonneg fun i _hi => ellipticParticleLebesgueDensity_nonneg N c (z i))

/-- Exact strict-domain Lebesgue density of the constructed probability ensemble. -/
theorem ellipticPolynomialEnsemble_eq_withDensity_volume (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    ellipticPolynomialEnsemble N c = (volume : Measure (Fin (N : ℕ) → ℂ)).withDensity
      (fun z => ENNReal.ofReal (ellipticEnsembleLebesgueDensity N c z)) := by
  rw [ellipticPolynomialEnsemble, ellipticParticleProduct_eq_withDensity N c hc,
    ← withDensity_mul _ (by
      exact ENNReal.measurable_ofReal.comp ((continuous_finsetProd _ fun i _hi =>
        (continuous_ellipticParticleLebesgueDensity N c).comp (continuous_apply i))).measurable) (by
      exact ENNReal.measurable_ofReal.comp (continuous_ellipticEnsembleDensity N).measurable)]
  congr 1
  funext z
  simp only [Pi.mul_apply, ellipticEnsembleLebesgueDensity]
  rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _hi => ellipticParticleLebesgueDensity_nonneg N c (z i))]
  congr 1
  ring

/-- The displayed complete Lebesgue density has total mass one. -/
theorem lintegral_ellipticEnsembleLebesgueDensity (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    (∫⁻ z : Fin (N : ℕ) → ℂ, ENNReal.ofReal (ellipticEnsembleLebesgueDensity N c z)) = 1 := by
  have := ellipticPolynomialEnsemble_isProbabilityMeasure N c hc
  have hm : ellipticPolynomialEnsemble N c Set.univ = 1 := measure_univ
  rw [ellipticPolynomialEnsemble_eq_withDensity_volume N c hc,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hm
  exact hm

/-- The normalized Lebesgue density is genuinely integrable and integrates to one. -/
theorem integral_ellipticEnsembleLebesgueDensity (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    (∫ z : Fin (N : ℕ) → ℂ, ellipticEnsembleLebesgueDensity N c z) = 1 := by
  have hi : Integrable (ellipticEnsembleLebesgueDensity N c) := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (continuous_ellipticEnsembleLebesgueDensity N c).aestronglyMeasurable
      (Filter.Eventually.of_forall (ellipticEnsembleLebesgueDensity_nonneg N c))).mp
    rw [lintegral_ellipticEnsembleLebesgueDensity N c hc]
    exact ENNReal.one_ne_top
  have h := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (ellipticEnsembleLebesgueDensity_nonneg N c))
  rw [lintegral_ellipticEnsembleLebesgueDensity N c hc] at h
  exact (ENNReal.ofReal_eq_one.mp h)

end HeatFlow
