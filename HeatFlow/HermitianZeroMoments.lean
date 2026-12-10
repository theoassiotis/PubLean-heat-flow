module

public import HeatFlow.GaussianTraceMoments

/-!
The finite empirical second-moment identity behind arXiv:2608.05185v2,
Lemma 5.1. This connects the literal normalized characteristic-polynomial root
measure to the Euclidean trace/Frobenius energy, including multiplicities.
No limiting spectral law or Wasserstein convergence is asserted.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal Topology

namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hermitian empirical eigenvalue measures are the normalized finite sum of
Dirac masses at the real eigenvalues, with every multiplicity retained. -/
theorem eigenvalueMeasure_eq_smul_sum_dirac (N : Size) (B : Mat N) (hB : B.IsHermitian) :
    eigenvalueMeasure N B = ((N : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ i : Fin (N : ℕ), Measure.dirac ((hB.eigenvalues i : ℝ) : ℂ) := by
  simp only [eigenvalueMeasure, zeroMeasure, hB.roots_charpoly_eq_eigenvalues,
    Multiset.map_map, Function.comp_def]
  rfl

/-- Every function integrates against the finite empirical measure by averaging
its values on the real eigenvalues. -/
theorem integral_eigenvalueMeasure_of_isHermitian (N : Size) (B : Mat N)
    (hB : B.IsHermitian) (f : ℂ → ℝ) :
    (∫ z, f z ∂eigenvalueMeasure N B) =
      ((N : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N : ℕ), f ((hB.eigenvalues i : ℝ) : ℂ) := by
  rw [eigenvalueMeasure_eq_smul_sum_dirac N B hB, integral_smul_measure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac]

/-- The trace is unchanged by conjugation with a unitary matrix. -/
theorem trace_unitary_conjugate (N : Size) (U : unitary (Mat N)) (D : Mat N) :
    Matrix.trace (Unitary.conjStarAlgAut ℂ (Mat N) U D) = Matrix.trace D := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp only [Unitary.coe_star_mul_self, Matrix.one_mul]

/-- The trace-square spectral identity uses the same real eigenvalue list as
the empirical root measure. -/
theorem trace_sq_eq_sum_eigenvalues_sq (N : Size) (B : Mat N) (hB : B.IsHermitian) :
    Matrix.trace (B ^ 2) = ∑ i : Fin (N : ℕ), ((hB.eigenvalues i : ℝ) : ℂ) ^ 2 := by
  conv_lhs => rw [hB.spectral_theorem, ← map_pow]
  rw [trace_unitary_conjugate, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

theorem trace_sq_eq_ofReal_frobeniusEnergy (N : Size) (B : Mat N) (hB : B.IsHermitian) :
    Matrix.trace (B ^ 2) = (frobeniusEnergy N B : ℂ) := by
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, frobeniusEnergy,
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hB.apply j i]
  simp only [Complex.star_def, Complex.mul_conj']
  push_cast
  ring

theorem sum_eigenvalues_sq_eq_frobeniusEnergy (N : Size) (B : Mat N) (hB : B.IsHermitian) :
    (∑ i : Fin (N : ℕ), (hB.eigenvalues i) ^ 2) = frobeniusEnergy N B := by
  apply Complex.ofReal_injective
  push_cast
  exact (trace_sq_eq_sum_eigenvalues_sq N B hB).symm.trans
    (trace_sq_eq_ofReal_frobeniusEnergy N B hB)

/-- The literal empirical complex-zero second moment equals normalized
Frobenius energy for a Hermitian matrix. -/
theorem integral_norm_sq_eigenvalueMeasure_of_isHermitian (N : Size) (B : Mat N)
    (hB : B.IsHermitian) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂eigenvalueMeasure N B) = frobeniusEnergy N B / (N : ℕ) := by
  rw [integral_eigenvalueMeasure_of_isHermitian N B hB]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [sum_eigenvalues_sq_eq_frobeniusEnergy N B hB]
  exact inv_mul_eq_div _ _

/-- The same second moment is the real part of normalized trace-square. -/
theorem integral_norm_sq_eigenvalueMeasure_eq_trace_sq (N : Size) (B : Mat N)
    (hB : B.IsHermitian) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂eigenvalueMeasure N B) = (Matrix.trace (B ^ 2)).re / (N : ℕ) := by
  rw [integral_norm_sq_eigenvalueMeasure_of_isHermitian N B hB,
    trace_sq_eq_ofReal_frobeniusEnergy N B hB, Complex.ofReal_re]

/-- The Hermitian boundary covariance makes the literal empirical second
moment agree almost surely with normalized Frobenius energy. -/
theorem EllipticGaussian.ae_secondMoment_eigenvalueMeasure_add
    {P : Measure Ω} {N : Size} {s : ℝ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s (s : ℂ) X) (A : Mat N) (hA : A.IsHermitian) :
    (fun ω => ∫ z : ℂ, ‖z‖ ^ 2 ∂eigenvalueMeasure N (A + X ω)) =ᵐ[P]
      (fun ω => frobeniusEnergy N (A + X ω) / (N : ℕ)) := by
  filter_upwards [h.ae_isHermitian] with ω hω
  exact integral_norm_sq_eigenvalueMeasure_of_isHermitian N (A + X ω) (hA.add hω)

theorem EllipticGaussian.integrable_secondMoment_eigenvalueMeasure_add
    {P : Measure Ω} {N : Size} {s : ℝ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s (s : ℂ) X) (A : Mat N) (hA : A.IsHermitian) :
    Integrable (fun ω => ∫ z : ℂ, ‖z‖ ^ 2 ∂eigenvalueMeasure N (A + X ω)) P :=
  ((h.integrable_frobeniusEnergy_add A).div_const (N : ℕ)).congr
    (h.ae_secondMoment_eigenvalueMeasure_add A hA).symm

/-- The source's exact expected empirical second moment at Hermitian covariance. -/
theorem EllipticGaussian.integral_secondMoment_eigenvalueMeasure_add
    {P : Measure Ω} {N : Size} {s : ℝ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s (s : ℂ) X) (A : Mat N) (hA : A.IsHermitian) :
    (∫ ω, ∫ z : ℂ, ‖z‖ ^ 2 ∂eigenvalueMeasure N (A + X ω) ∂P) =
      frobeniusEnergy N A / (N : ℕ) + s :=
  (integral_congr_ae (h.ae_secondMoment_eigenvalueMeasure_add A hA)).trans
    (h.integral_normalized_frobeniusEnergy_add A)

theorem EllipticGaussian.integral_secondMoment_eigenvalueMeasure_add_le
    {P : Measure Ω} {N : Size} {s : ℝ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s (s : ℂ) X) (A : Mat N) (hA : A.IsHermitian) :
    (∫ ω, ∫ z : ℂ, ‖z‖ ^ 2 ∂eigenvalueMeasure N (A + X ω) ∂P) ≤ operatorNorm N A ^ 2 + s := by
  rw [integral_congr_ae (h.ae_secondMoment_eigenvalueMeasure_add A hA)]
  exact h.integral_normalized_frobeniusEnergy_add_le A

theorem EllipticGaussian.integral_secondMoment_eigenvalueMeasure_add_le_of_operatorNorm_le
    {P : Measure Ω} {N : Size} {s : ℝ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s (s : ℂ) X) (A : Mat N) (hA : A.IsHermitian)
    {M : ℝ} (hM : operatorNorm N A ≤ M) :
    (∫ ω, ∫ z : ℂ, ‖z‖ ^ 2 ∂eigenvalueMeasure N (A + X ω) ∂P) ≤ M ^ 2 + s := by
  rw [integral_congr_ae (h.ae_secondMoment_eigenvalueMeasure_add A hA)]
  exact h.integral_normalized_frobeniusEnergy_add_le_of_operatorNorm_le A hM


/-- The expectation identity in the paper's normalized trace notation. -/
theorem EllipticGaussian.integral_secondMoment_eigenvalueMeasure_add_eq_trace
    {P : Measure Ω} {N : Size} {s : ℝ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s (s : ℂ) X) (A : Mat N) (hA : A.IsHermitian) :
    (∫ ω, ∫ z : ℂ, ‖z‖ ^ 2 ∂eigenvalueMeasure N (A + X ω) ∂P) =
      (Matrix.trace (A ^ 2)).re / (N : ℕ) + s := by
  rw [h.integral_secondMoment_eigenvalueMeasure_add A hA,
    trace_sq_eq_ofReal_frobeniusEnergy N A hA, Complex.ofReal_re]

/-- The uniform empirical second-moment bound for the boundary mean laws follows at every size
from the actual Gaussian covariance contract and the exact Euclidean operator
bound. It does not assert a limiting law or a Wasserstein upgrade. -/
theorem uniform_integral_secondMoment_eigenvalueMeasure_add_le
    (P : Measure Ω) (s : ℝ) (A : MatrixSequence) (X : RandomMatrixSequence Ω)
    (hX : ∀ N, EllipticGaussian P N s (s : ℂ) (X N))
    (hA : ∀ N, (A N).IsHermitian) {M : ℝ} (hM : ∀ N, operatorNorm N (A N) ≤ M) :
    ∀ N, (∫ ω, ∫ z : ℂ, ‖z‖ ^ 2 ∂eigenvalueMeasure N (A N + X N ω) ∂P) ≤ M ^ 2 + s :=
  fun N => (hX N).integral_secondMoment_eigenvalueMeasure_add_le_of_operatorNorm_le
    (A N) (hA N) (hM N)

end HeatFlow
