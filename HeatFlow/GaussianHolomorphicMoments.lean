module

public import HeatFlow.GUETraceSteinRecursion
public import Mathlib.Data.Finsupp.WellFounded

/-! Holomorphic polynomial expectations depend only on matrix pseudocovariance. -/
@[expose] public section
noncomputable section
open MeasureTheory MvPolynomial
namespace HeatFlow

/-- Two actual Gaussian matrix laws with the same pseudocovariance have
identical holomorphic polynomial expectations, even with different real variances. -/
theorem EllipticGaussian.integral_polynomial_eq_of_pseudocovariance
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {N : Size} {v w : ℝ} {c : ℂ}
    {X : Ω → Mat N} {Y : Ξ → Mat N}
    (hX : EllipticGaussian P N v c X) (hY : EllipticGaussian Q N w c Y)
    (p : MvPolynomial (EllipticCoordinateIndex N) ℂ) :
    (∫ ω, eval (fun ij => X ω ij.1 ij.2) p ∂P) =
      ∫ ξ, eval (fun ij => Y ξ ij.1 ij.2) p ∂Q := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hm (d : EllipticCoordinateIndex N →₀ ℕ) : ∀ a : ℂ,
      (∫ ω, eval (fun ij => X ω ij.1 ij.2) (monomial d a) ∂P) =
        ∫ ξ, eval (fun ij => Y ξ ij.1 ij.2) (monomial d a) ∂Q := by
    induction d using WellFoundedLT.induction with
    | ind d ih =>
      intro a
      by_cases hd : d = 0
      · subst d; simp
      · have hex : ∃ ij, d ij ≠ 0 := by
          by_contra! hh
          apply hd
          ext ij
          exact hh ij
        obtain ⟨ij, hij⟩ := hex
        let e := d - Finsupp.single ij 1
        have hle : Finsupp.single ij 1 ≤ d := Finsupp.single_le_iff.mpr (by omega)
        have he : e + Finsupp.single ij 1 = d := tsub_add_cancel_of_le hle
        have helt : e < d := by
          refine lt_of_le_of_ne tsub_le_self ?_
          intro hh
          have hh' := congrArg (fun f : EllipticCoordinateIndex N →₀ ℕ => f ij) hh
          simp only [e, Finsupp.tsub_apply, Finsupp.single_eq_same] at hh'
          omega
        have hf : e - Finsupp.single (ij.2,ij.1) 1 < d :=
          lt_of_le_of_lt tsub_le_self helt
        have hpoly : monomial d a = MvPolynomial.X ij * monomial e a := by
          rw [← he, monomial_add_single]
          simp [mul_comm]
        simp_rw [hpoly, map_mul, eval_X]
        rw [hX.integral_polynomial_entry_stein ij.1 ij.2,
          hY.integral_polynomial_entry_stein ij.1 ij.2]
        simp only [pderiv_monomial]
        rw [ih _ hf]
  induction p using MvPolynomial.induction_on' with
  | monomial d a => exact hm d a
  | add p q hp hq =>
    have hx (r : MvPolynomial (EllipticCoordinateIndex N) ℂ) :=
      (hX.allFiniteLp_polynomial r 1 (by norm_num)).integrable (by norm_num)
    have hy (r : MvPolynomial (EllipticCoordinateIndex N) ℂ) :=
      (hY.allFiniteLp_polynomial r 1 (by norm_num)).integrable (by norm_num)
    simp only [map_add, integral_add (hx p) (hx q), integral_add (hy p) (hy q), hp, hq]

end HeatFlow
