module

public import HeatFlow.PolynomialIntervalDerivative
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Polynomial

namespace HeatFlow

/-- The checked complex derivative bound translated to any nondegenerate real interval. -/
theorem norm_derivative_eval_le_realInterval (a b : ℝ) (hab : a < b)
    (p : Polynomial ℂ) (d : ℕ) (hp : p.natDegree ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ Icc a b, ‖p.eval (x : ℂ)‖ ≤ B) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖p.derivative.eval (x : ℂ)‖ ≤ 4 * ((d : ℝ) + 1) * (d : ℝ) ^ 2 / (b - a) * B := by
  let m : ℝ := (a + b) / 2
  let R : ℝ := (b - a) / 2
  let q : Polynomial ℂ := p.comp (X + C (m : ℂ))
  have hR : 0 < R := by dsimp [R]; linarith
  have hq : q.natDegree ≤ d := by
    simpa only [q, natDegree_comp, natDegree_X_add_C, mul_one] using hp
  have hqb : ∀ y ∈ Icc (-R) R, ‖q.eval (y : ℂ)‖ ≤ B := by
    intro y hy
    have hmem : y + m ∈ Icc a b := by
      dsimp [R, m] at *
      constructor <;> linarith [hy.1, hy.2]
    simpa [q, Complex.ofReal_add] using hb (y + m) hmem
  have hx' : x - m ∈ Icc (-R) R := by
    dsimp [R, m]
    constructor <;> linarith [hx.1, hx.2]
  have h := norm_derivative_eval_le_symmetricInterval R hR q d hq hB hqb hx'
  have he : q.derivative.eval ((x - m : ℝ) : ℂ) = p.derivative.eval (x : ℂ) := by
    simp [q, derivative_comp, Complex.ofReal_sub]
  rw [he] at h
  convert h using 1
  dsimp [R]
  field_simp
  ring

/-- Explicit local polynomial control for arbitrary complex coefficients on a real interval. -/
theorem norm_polynomial_eval_sub_le_realInterval (a b : ℝ) (hab : a < b)
    (p : Polynomial ℂ) (d : ℕ) (hp : p.natDegree ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ Icc a b, ‖p.eval (x : ℂ)‖ ≤ B) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖p.eval (y : ℂ) - p.eval (x : ℂ)‖ ≤
      (4 * ((d : ℝ) + 1) * (d : ℝ) ^ 2 / (b - a) * B) * |y - x| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (f := fun z : ℝ => p.eval (z : ℂ))
    (f' := fun z : ℝ => p.derivative.eval (z : ℂ)) (s := Icc a b) (x := x) (y := y)
    (fun z _ => ((p.hasDerivAt (z : ℂ)).comp_ofReal).hasDerivWithinAt)
    (fun z hz => norm_derivative_eval_le_realInterval a b hab p d hp hB hb hz)
    (convex_Icc a b) hx hy

end HeatFlow
