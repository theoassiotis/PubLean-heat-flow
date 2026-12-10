module

public import HeatFlow.OrthogonalDeterminant
public import HeatFlow.GaussianHermiteOrthogonality
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section
noncomputable section

open MeasureTheory Finset Polynomial

namespace HeatFlow

/-- The scalar reference probability used by the variance-one elliptic polynomial ensemble. -/
def ellipticParticleReference (N : Size) (c : ℂ) : Measure ℂ :=
  ellipticScalarGaussian (1 / (N : ℕ)) (c / (N : ℕ))

instance ellipticParticleReference_probability (N : Size) (c : ℂ) :
    IsProbabilityMeasure (ellipticParticleReference N c) := by
  unfold ellipticParticleReference
  infer_instance

/-- Product reference law on uniformly ordered particle coordinates. -/
def ellipticParticleProduct (N : Size) (c : ℂ) : Measure (Fin (N : ℕ) → ℂ) :=
  Measure.pi fun _ => ellipticParticleReference N c

instance ellipticParticleProduct_probability (N : Size) (c : ℂ) :
    IsProbabilityMeasure (ellipticParticleProduct N c) := by
  unfold ellipticParticleProduct
  infer_instance

/-- Squared norm of the monic degree-k heat-Hermite polynomial in the scalar reference law. -/
def ellipticHermiteNormSq (N : Size) (k : ℕ) : ℝ :=
  (k.factorial : ℝ) / (N : ℕ) ^ k

/-- The exact Vandermonde ensemble normalizing constant. -/
def ellipticEnsembleNormalization (N : Size) : ℝ :=
  ((N : ℕ).factorial : ℝ) * ∏ k : Fin (N : ℕ), ellipticHermiteNormSq N k

theorem ellipticHermiteNormSq_pos (N : Size) (k : ℕ) : 0 < ellipticHermiteNormSq N k := by
  unfold ellipticHermiteNormSq
  positivity

theorem ellipticEnsembleNormalization_pos (N : Size) : 0 < ellipticEnsembleNormalization N := by
  unfold ellipticEnsembleNormalization
  exact mul_pos (by positivity) (Finset.prod_pos fun k hk => ellipticHermiteNormSq_pos N k)

/-- Heat-Hermite evaluation determinants are literally the Vandermonde determinant. -/
theorem det_heatHermite_evaluation_eq_vandermonde (N : Size) (c : ℂ)
    (z : Fin (N : ℕ) → ℂ) :
    (basisEvaluationMatrix (fun k : Fin (N : ℕ) => (heatHermite N c k).eval) z).det =
      (Matrix.vandermonde z).det := by
  exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde z
    (fun k : Fin (N : ℕ) => heatHermite N c k)
    (fun k => heatHermite_natDegree N c k) (fun k => heatHermite_monic N c k)).symm

/-- Actual scalar orthogonality with the paper's exact factorial/power normalization. -/
theorem integral_ellipticParticleReference_heatHermite (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (k l : ℕ) :
    (∫ z : ℂ, (heatHermite N c k).eval z * star ((heatHermite N c l).eval z)
      ∂ellipticParticleReference N c) =
      if k = l then (ellipticHermiteNormSq N k : ℂ) else 0 := by
  have h := integral_ellipticScalarGaussian_heatHermite N 1 c hc k l
  simpa [ellipticParticleReference, ellipticHermiteNormSq, div_pow, div_eq_mul_inv] using h

/-- The squared Vandermonde is integrable under the actual product Gaussian reference. -/
theorem integrable_vandermonde_norm_sq_ellipticParticleProduct (N : Size) (c : ℂ) :
    Integrable (fun z => ‖(Matrix.vandermonde z).det‖ ^ 2) (ellipticParticleProduct N c) := by
  have h := integrable_det_basisEvaluationMatrix_mul_star (ellipticParticleReference N c)
    (fun k : Fin (N : ℕ) => (heatHermite N c k).eval)
    (fun k l => integrable_ellipticScalarGaussian_polynomial_mul_star _ _ _ _)
  have he (z : Fin (N : ℕ) → ℂ) := det_heatHermite_evaluation_eq_vandermonde N c z
  simpa only [norm_mul, norm_star, ← pow_two, he, ellipticParticleProduct] using h.norm

/-- The exact finite normalization in Lemma 3.1, obtained without any matrix eigenlaw assumption. -/
theorem integral_vandermonde_norm_sq_ellipticParticleProduct (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    (∫ z, ‖(Matrix.vandermonde z).det‖ ^ 2 ∂ellipticParticleProduct N c) =
      ellipticEnsembleNormalization N := by
  have h := integral_norm_sq_det_basisEvaluationMatrix (ellipticParticleReference N c)
    (fun k : Fin (N : ℕ) => (heatHermite N c k).eval)
    (fun k : Fin (N : ℕ) => ellipticHermiteNormSq N k)
    (fun k l => integrable_ellipticScalarGaussian_polynomial_mul_star _ _ _ _)
    (fun k l => by simpa only [Fin.val_inj] using
      integral_ellipticParticleReference_heatHermite N c hc k l)
  simpa only [det_heatHermite_evaluation_eq_vandermonde, Fintype.card_fin,
    ellipticEnsembleNormalization, ellipticParticleProduct] using h

/-- Density with respect to the scalar-product reference probability. -/
def ellipticEnsembleDensity (N : Size) (z : Fin (N : ℕ) → ℂ) : ℝ :=
  ‖(Matrix.vandermonde z).det‖ ^ 2 / ellipticEnsembleNormalization N

theorem ellipticEnsembleDensity_nonneg (N : Size) (z : Fin (N : ℕ) → ℂ) :
    0 ≤ ellipticEnsembleDensity N z := div_nonneg (sq_nonneg _) (ellipticEnsembleNormalization_pos N).le

theorem integrable_ellipticEnsembleDensity (N : Size) (c : ℂ) :
    Integrable (ellipticEnsembleDensity N) (ellipticParticleProduct N c) :=
  (integrable_vandermonde_norm_sq_ellipticParticleProduct N c).div_const _

theorem integral_ellipticEnsembleDensity (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    (∫ z, ellipticEnsembleDensity N z ∂ellipticParticleProduct N c) = 1 := by
  change (∫ z, ‖(Matrix.vandermonde z).det‖ ^ 2 / ellipticEnsembleNormalization N
    ∂ellipticParticleProduct N c) = 1
  rw [integral_div, integral_vandermonde_norm_sq_ellipticParticleProduct N c hc]
  exact div_self (ellipticEnsembleNormalization_pos N).ne'

/-- The actual normalized finite polynomial ensemble measure. Its identification
with a matrix eigenvalue pushforward is a separate theorem. -/
def ellipticPolynomialEnsemble (N : Size) (c : ℂ) : Measure (Fin (N : ℕ) → ℂ) :=
  (ellipticParticleProduct N c).withDensity (fun z => ENNReal.ofReal (ellipticEnsembleDensity N z))

/-- The polynomial ensemble is an actual probability measure, not a formal density. -/
theorem ellipticPolynomialEnsemble_isProbabilityMeasure (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    IsProbabilityMeasure (ellipticPolynomialEnsemble N c) := by
  constructor
  rw [ellipticPolynomialEnsemble, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_ellipticEnsembleDensity N c)
      (Filter.Eventually.of_forall (ellipticEnsembleDensity_nonneg N)),
    integral_ellipticEnsembleDensity N c hc, ENNReal.ofReal_one]

/-- Probability-valued form of the normalized finite elliptic polynomial ensemble. -/
def ellipticPolynomialEnsembleLaw (N : Size) (c : ℂ) (hc : ‖c‖ < 1) :
    ProbabilityMeasure (Fin (N : ℕ) → ℂ) :=
  ⟨ellipticPolynomialEnsemble N c, ellipticPolynomialEnsemble_isProbabilityMeasure N c hc⟩

end HeatFlow
