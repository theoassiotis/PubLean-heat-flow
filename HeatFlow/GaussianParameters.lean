module

public import HeatFlow.GaussianIntegrability
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace HeatFlow

/-- The real second moment of each matrix entry has the source normalization. -/
theorem EllipticGaussian.integral_norm_sq_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (i j : Fin (N : ℕ)) :
    (∫ ω, ‖X ω i j‖ ^ 2 ∂P) = s / (N : ℕ) := by
  have hc := h.covariance i j i j
  simp only [ite_true, mul_one] at hc
  change (∫ ω, X ω i j * star (X ω i j) ∂P) = (s : ℂ) / (N : ℕ) at hc
  have hmul (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℝ) := by
    have hz : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq] at hz
    exact hz
  simp_rw [hmul] at hc
  rw [integral_complex_ofReal (f := fun ω => ‖X ω i j‖ ^ 2) (μ := P)] at hc
  exact_mod_cast hc

/-- Every squared entry norm is integrable. -/
theorem EllipticGaussian.integrable_norm_sq_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (i j : Fin (N : ℕ)) :
    Integrable (fun ω => ‖X ω i j‖ ^ 2) P := by
  simpa only [norm_mul, norm_star, pow_two] using
    (h.integrable_entry_mul_star i j i j).norm

/-- The Gaussian covariance specification forces nonnegative variance. -/
theorem EllipticGaussian.variance_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) : 0 ≤ s := by
  let i : Fin (N : ℕ) := ⟨0, N.pos⟩
  have hn : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
  have hs : 0 ≤ s / (N : ℕ) := by
    rw [← h.integral_norm_sq_entry i i]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have := mul_nonneg hs hn.le
  simpa only [div_mul_cancel₀ s (ne_of_gt hn)] using this

/-- The source's covariance disk is necessary, including its boundary. -/
theorem EllipticGaussian.norm_covariance_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) : ‖c‖ ≤ s := by
  let i : Fin (N : ℕ) := ⟨0, N.pos⟩
  have hn : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
  have hc : (∫ ω, X ω i i * X ω i i ∂P) = c / (N : ℕ) := by
    simpa only [ite_true, mul_one] using h.pseudocovariance i i i i
  have hb : ‖c‖ / (N : ℕ) ≤ s / (N : ℕ) := by
    calc
      ‖c‖ / (N : ℕ) = ‖c / (N : ℕ)‖ := by simp
      _ ≤ ∫ ω, ‖X ω i i * X ω i i‖ ∂P := by
        rw [← hc]
        exact norm_integral_le_integral_norm _
      _ = s / (N : ℕ) := by
        simp_rw [norm_mul, ← pow_two]
        exact h.integral_norm_sq_entry i i
  exact (div_le_div_iff_of_pos_right hn).mp hb

/-- Zero variance forces every entry to vanish almost surely. -/
theorem EllipticGaussian.ae_entry_eq_zero_of_variance_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N 0 c X) (i j : Fin (N : ℕ)) :
    ∀ᵐ ω ∂P, X ω i j = 0 := by
  have hz : (∫ ω, ‖X ω i j‖ ^ 2 ∂P) = 0 := by
    simpa using h.integral_norm_sq_entry i j
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (h.integrable_norm_sq_entry i j)).mp hz
  filter_upwards [hae] with ω hω
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- The zero-variance matrix is the zero matrix on a single common event. -/
theorem EllipticGaussian.ae_eq_zero_of_variance_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N 0 c X) : ∀ᵐ ω ∂P, X ω = 0 := by
  have hall : ∀ᵐ ω ∂P, ∀ i j, X ω i j = 0 :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => h.ae_entry_eq_zero_of_variance_zero i j))
  filter_upwards [hall] with ω hω
  ext i j
  exact hω i j

/-- Zero variance has the Dirac law, with no coupling assumption. -/
theorem EllipticGaussian.map_eq_dirac_zero_of_variance_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N 0 c X) : P.map X = Measure.dirac 0 := by
  have := h.isProbabilityMeasure
  rw [Measure.map_congr h.ae_eq_zero_of_variance_zero]
  simp

end HeatFlow
