module

public import HeatFlow.GaussianHermitian
public import HeatFlow.ZeroMeasure
public import HeatFlow.Reuse
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Ring

/-!
Elementary second moments used in arXiv:2608.05185v2, Lemma 5.1.
Finite expectation identities do not establish a deformed-GUE limit or a
Wasserstein convergence theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal Topology

namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The squared Frobenius energy, explicitly a sum of entry norms; this does not
change the matrix norm instance or the paper's Euclidean operator norm. -/
def frobeniusEnergy (N : Size) (A : Mat N) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem EllipticGaussian.integrable_shifted_entry_mul
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (a b : ℂ) (i j k l : Fin (N : ℕ)) :
    Integrable (fun ω => (a + X ω i j) * (b + X ω k l)) P := by
  have := h.isProbabilityMeasure
  exact ((memLp_const a).add (h.memLp_entry 2 (by simp) i j)).integrable_mul
    ((memLp_const b).add (h.memLp_entry 2 (by simp) k l))

theorem EllipticGaussian.integral_shifted_entry_mul_swap
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (a b : ℂ) (i j : Fin (N : ℕ)) :
    (∫ ω, (a + X ω i j) * (b + X ω j i) ∂P) = a * b + c / (N : ℕ) := by
  change Ω → Fin (N : ℕ) → Fin (N : ℕ) → ℂ at X
  have := h.isProbabilityMeasure
  have h0 : Integrable (fun _ : Ω => a * b) P := integrable_const _
  have h1 := (h.integrable_entry j i).const_mul a
  have h2 := (h.integrable_entry i j).mul_const b
  have h3 := h.integrable_entry_mul i j j i
  have heq (ω : Ω) : (a + X ω i j) * (b + X ω j i) =
      a * b + a * X ω j i + X ω i j * b + X ω i j * X ω j i := by ring
  simp_rw [heq]
  rw [integral_add (f := fun ω => a * b + a * X ω j i + X ω i j * b)
      ((h0.add h1).add h2) h3,
    integral_add (f := fun ω => a * b + a * X ω j i) (h0.add h1) h2,
    integral_add h0 h1, integral_const_mul a (fun ω => X ω j i),
    integral_mul_const b (fun ω => X ω i j), h.centered i j, h.centered j i]
  have hc : (∫ ω, X ω i j * X ω j i ∂P) = c / (N : ℕ) := by
    simpa only [ite_true, mul_one] using h.pseudocovariance i j j i
  simp [hc]

theorem EllipticGaussian.integrable_trace_sq_add
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (A : Mat N) :
    Integrable (fun ω => Matrix.trace ((A + X ω) ^ 2)) P := by
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact h.integrable_shifted_entry_mul (A i j) (A j i) i j j i

/-- The exact complex trace-square identity, with no Hermitian hypothesis. -/
theorem EllipticGaussian.integral_trace_sq_add
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (A : Mat N) :
    (∫ ω, Matrix.trace ((A + X ω) ^ 2) ∂P) = Matrix.trace (A ^ 2) + (N : ℕ) * c := by
  have hn : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.pos.ne'
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum (Finset.univ) (fun j _ =>
      h.integrable_shifted_entry_mul _ _ _ _ _ _), h.integral_shifted_entry_mul_swap,
      Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro i _
    apply integrable_finsetSum
    intro j _
    exact h.integrable_shifted_entry_mul _ _ _ _ _ _

private theorem norm_sq_add_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := by
  simpa only [Complex.normSq_eq_norm_sq, Complex.star_def] using Complex.normSq_add a b

theorem EllipticGaussian.integrable_norm_sq_add_entry
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (a : ℂ) (i j : Fin (N : ℕ)) :
    Integrable (fun ω => ‖a + X ω i j‖ ^ 2) P := by
  have := h.isProbabilityMeasure
  exact ((memLp_const a).add (h.memLp_entry 2 (by simp) i j)).integrable_norm_pow
    (by norm_num : (2 : ℕ) ≠ 0)

theorem EllipticGaussian.integral_norm_sq_add_entry
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (a : ℂ) (i j : Fin (N : ℕ)) :
    (∫ ω, ‖a + X ω i j‖ ^ 2 ∂P) = ‖a‖ ^ 2 + s / (N : ℕ) := by
  change Ω → Fin (N : ℕ) → Fin (N : ℕ) → ℂ at X
  have := h.isProbabilityMeasure
  have hstar : Integrable (fun ω => star (X ω i j)) P :=
    memLp_one_iff_integrable.mp (h.memLp_entry 1 (by simp) i j).star
  have hc : Integrable (fun ω => (a * star (X ω i j)).re) P := (hstar.const_mul a).re
  have hmean : (∫ ω, (a * star (X ω i j)).re ∂P) = 0 := by
    calc
      _ = (∫ ω, a * star (X ω i j) ∂P).re := by exact integral_re (hstar.const_mul a)
      _ = 0 := by
        rw [integral_const_mul]
        simp only [Complex.star_def, integral_conj, h.centered, map_zero, mul_zero, Complex.zero_re]
  simp_rw [norm_sq_add_complex]
  rw [integral_add (f := fun ω => ‖a‖ ^ 2 + ‖X ω i j‖ ^ 2)
      (g := fun ω => 2 * (a * star (X ω i j)).re)
      ((integrable_const _).add (h.integrable_norm_sq_entry i j)) (hc.const_mul 2),
    integral_add (integrable_const _) (h.integrable_norm_sq_entry i j), integral_const_mul,
    hmean, h.integral_norm_sq_entry]
  simp

theorem EllipticGaussian.integrable_frobeniusEnergy_add
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (A : Mat N) :
    Integrable (fun ω => frobeniusEnergy N (A + X ω)) P := by
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact h.integrable_norm_sq_add_entry (A i j) i j

/-- The exact real Frobenius second-moment identity, without Hermitian or
independence assumptions beyond the given Gaussian matrix contract. -/
theorem EllipticGaussian.integral_frobeniusEnergy_add
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (A : Mat N) :
    (∫ ω, frobeniusEnergy N (A + X ω) ∂P) = frobeniusEnergy N A + (N : ℕ) * s := by
  have hn : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  simp only [frobeniusEnergy, Matrix.add_apply]
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum (Finset.univ) (fun j _ => h.integrable_norm_sq_add_entry _ _ _),
      h.integral_norm_sq_add_entry, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro i _
    apply integrable_finsetSum
    intro j _
    exact h.integrable_norm_sq_add_entry _ _ _


/-- Each column's Euclidean energy is bounded by the square of the exact
Euclidean operator norm used in the paper. No matrix norm instance is changed. -/
theorem column_energy_le_operatorNorm_sq (N : Size) (A : Mat N) (j : Fin (N : ℕ)) :
    (∑ i, ‖A i j‖ ^ 2) ≤ operatorNorm N A ^ 2 := by
  let T := Matrix.toEuclideanCLM (n := Fin (N : ℕ)) (𝕜 := ℂ) A
  let e : EuclideanSpace ℂ (Fin (N : ℕ)) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hb : ‖T e‖ ≤ operatorNorm N A := by
    simpa [T, e, operatorNorm] using T.le_opNorm e
  have he : ‖T e‖ ^ 2 = ∑ i, ‖A i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [T, e]
  rw [← he]
  exact (sq_le_sq₀ (norm_nonneg _) (by exact norm_nonneg T)).mpr hb

theorem frobeniusEnergy_le_mul_operatorNorm_sq (N : Size) (A : Mat N) :
    frobeniusEnergy N A ≤ (N : ℕ) * operatorNorm N A ^ 2 := by
  calc
    frobeniusEnergy N A = ∑ j, ∑ i, ‖A i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _j : Fin (N : ℕ), operatorNorm N A ^ 2 :=
      Finset.sum_le_sum fun j _ => column_energy_le_operatorNorm_sq N A j
    _ = (N : ℕ) * operatorNorm N A ^ 2 := by simp [nsmul_eq_mul]

/-- The normalized expected Frobenius energy has the source's exact deterministic
term plus `s`. At Hermitian covariance this is the empirical second moment. -/
theorem EllipticGaussian.integral_normalized_frobeniusEnergy_add
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (A : Mat N) :
    (∫ ω, frobeniusEnergy N (A + X ω) / (N : ℕ) ∂P) =
      frobeniusEnergy N A / (N : ℕ) + s := by
  have hn : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  rw [integral_div, h.integral_frobeniusEnergy_add]
  field_simp

theorem EllipticGaussian.integral_normalized_frobeniusEnergy_add_le
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (A : Mat N) :
    (∫ ω, frobeniusEnergy N (A + X ω) / (N : ℕ) ∂P) ≤ operatorNorm N A ^ 2 + s := by
  rw [h.integral_normalized_frobeniusEnergy_add]
  have hb : frobeniusEnergy N A / (N : ℕ) ≤ operatorNorm N A ^ 2 := by
    apply (div_le_iff₀ (show (0 : ℝ) < (N : ℕ) by exact_mod_cast N.pos)).mpr
    simpa only [mul_comm] using frobeniusEnergy_le_mul_operatorNorm_sq N A
  linarith

theorem EllipticGaussian.integral_normalized_frobeniusEnergy_add_le_of_operatorNorm_le
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (A : Mat N) {M : ℝ} (hM : operatorNorm N A ≤ M) :
    (∫ ω, frobeniusEnergy N (A + X ω) / (N : ℕ) ∂P) ≤ M ^ 2 + s := by
  have hsq := (sq_le_sq₀ (show 0 ≤ operatorNorm N A by exact norm_nonneg _)
    ((show 0 ≤ operatorNorm N A by exact norm_nonneg _).trans hM)).mpr hM
  have hb := h.integral_normalized_frobeniusEnergy_add_le A
  linarith

end HeatFlow
