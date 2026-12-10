module

public import HeatFlow.GaussianParameters
public import HeatFlow.GaussianAffine
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace HeatFlow

private theorem norm_sq_sub_star (x y : ℂ) :
    ‖x - star y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x * y).re := by
  calc
    _ = Complex.normSq (x - star y) := (Complex.normSq_eq_norm_sq _).symm
    _ = Complex.normSq x + Complex.normSq (star y) - 2 * (x * star (star y)).re :=
      Complex.normSq_sub x (star y)
    _ = _ := by simp only [Complex.normSq_eq_norm_sq, norm_star, star_star]

/-- The mean squared failure of Hermitian symmetry is explicit. -/
theorem EllipticGaussian.integral_norm_sq_sub_star_entry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s c X) (i j : Fin (N : ℕ)) :
    (∫ ω, ‖X ω i j - star (X ω j i)‖ ^ 2 ∂P) =
      2 * (s - c.re) / (N : ℕ) := by
  have hc : (∫ ω, X ω i j * X ω j i ∂P) = c / (N : ℕ) := by
    simpa only [ite_true, mul_one] using h.pseudocovariance i j j i
  have hr : (∫ ω, (X ω i j * X ω j i).re ∂P) = c.re / (N : ℕ) := by
    have he : (∫ ω, (X ω i j * X ω j i).re ∂P) =
        (∫ ω, X ω i j * X ω j i ∂P).re :=
      integral_re (h.integrable_entry_mul i j j i)
    rw [hc] at he
    simpa using he
  have hsum : Integrable (fun ω => ‖X ω i j‖ ^ 2 + ‖X ω j i‖ ^ 2) P :=
    (h.integrable_norm_sq_entry i j).add (h.integrable_norm_sq_entry j i)
  have hprod : Integrable (fun ω => (X ω i j * X ω j i).re) P :=
    (h.integrable_entry_mul i j j i).re
  have htwice : Integrable (fun ω => 2 * (X ω i j * X ω j i).re) P := hprod.const_mul 2
  simp_rw [norm_sq_sub_star]
  rw [integral_sub hsum htwice,
    integral_add (h.integrable_norm_sq_entry i j) (h.integrable_norm_sq_entry j i),
    integral_const_mul, h.integral_norm_sq_entry i j, h.integral_norm_sq_entry j i, hr]
  ring

/-- The covariance endpoint `c=s` is supported on Hermitian matrices. -/
theorem EllipticGaussian.ae_isHermitian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {X : Ω → Mat N}
    (h : EllipticGaussian P N s (s : ℂ) X) : ∀ᵐ ω ∂P, (X ω).IsHermitian := by
  have hentry (i j : Fin (N : ℕ)) : ∀ᵐ ω ∂P, X ω i j = star (X ω j i) := by
    have hz : (∫ ω, ‖X ω i j - star (X ω j i)‖ ^ 2 ∂P) = 0 := by
      rw [h.integral_norm_sq_sub_star_entry, Complex.ofReal_re, sub_self, mul_zero, zero_div]
    have hint : Integrable (fun ω => ‖X ω i j - star (X ω j i)‖ ^ 2) P := by
      simp_rw [norm_sq_sub_star]
      exact ((h.integrable_norm_sq_entry i j).add (h.integrable_norm_sq_entry j i)).sub
        ((h.integrable_entry_mul i j j i).re.const_mul 2)
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp hz
    filter_upwards [hae] with ω hω
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  have hall : ∀ᵐ ω ∂P, ∀ i j, X ω i j = star (X ω j i) :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => hentry i j))
  filter_upwards [hall] with ω hω
  exact Matrix.IsHermitian.ext (fun i j => (hω i j).symm)

/-- A boundary covariance lies on the corresponding rotated Hermitian line. -/
theorem EllipticGaussian.ae_isHermitian_rotate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s : ℝ} {X : Ω → Mat N} (u : ℂ)
    (hu : ‖u‖ = 1) (h : EllipticGaussian P N s ((s : ℂ) * u ^ 2) X) :
    ∀ᵐ ω ∂P, (u⁻¹ • X ω).IsHermitian := by
  have hu0 : u ≠ 0 := by
    intro he
    simp [he] at hu
  have hc : (u⁻¹) ^ 2 * ((s : ℂ) * u ^ 2) = (s : ℂ) := by
    field_simp [hu0]
  have hr : EllipticGaussian P N s (s : ℂ) (fun ω i j => u⁻¹ * X ω i j) := by
    simpa only [hc] using h.rotate u⁻¹ (by simp only [norm_inv, hu, inv_one])
  exact hr.ae_isHermitian

end HeatFlow
