module

public import HeatFlow.HeatAffine
public import HeatFlow.HeatHermiteMehler
public import HeatFlow.PlanarStirlingTails
public import HeatFlow.SemicirclePotentialFormula
public import HeatFlow.Arcsine
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open Filter Polynomial
open scoped Topology BigOperators

namespace HeatFlow

private theorem heatHermite_eval_real_scale (N : Size) (r x : ℝ) (k : ℕ) :
    (heatHermite N ((r ^ 2 : ℝ) : ℂ) k).eval ((r * x : ℝ) : ℂ) =
      (r : ℂ) ^ k * (heatHermite N 1 k).eval (x : ℂ) := by
  have h := congrArg (Polynomial.eval (x : ℂ))
    (heat_comp_affine N (-1) (X ^ k) (r : ℂ) (0 : ℂ))
  simp only [C_0, add_zero, pow_comp, X_comp, mul_pow, ← C_pow, heat_C_mul,
    eval_mul, eval_C, eval_comp, eval_X, neg_mul, one_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul] at h
  simpa only [heatHermite, ← Complex.ofReal_pow] using h.symm

private theorem ellipticScalarQuadratic_real_scale {l x : ℝ} (hl : 0 < l) (hl₁ : l < 1) :
    ellipticScalarQuadratic 1 (l : ℂ) 0 ((Real.sqrt l * x : ℝ) : ℂ) =
      l * x ^ 2 / (1 + l) := by
  unfold ellipticScalarQuadratic
  simp only [sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
    one_mul, one_pow, abs_of_pos hl]
  have hpos : 0 < 1 + l := by positivity
  have hne : 1 - l ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    nlinarith
  rw [mul_pow, Real.sq_sqrt hl.le]
  field_simp [hne, hpos.ne']
  ring

private theorem heatHermite_real_scale_norm_sq (N : Size) {l x : ℝ} (hl : 0 < l) (k : ℕ) :
    ‖(heatHermite N (l : ℂ) k).eval ((Real.sqrt l * x : ℝ) : ℂ)‖ ^ 2 =
      l ^ k * ‖(heatHermite N 1 k).eval (x : ℂ)‖ ^ 2 := by
  have h := heatHermite_eval_real_scale N (Real.sqrt l) x k
  rw [Real.sq_sqrt hl.le] at h
  rw [h, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← pow_mul, mul_comm k,
    pow_mul, Real.sq_sqrt hl.le]

/-- Finite real boundary Mehler bound. The damping parameter is strictly less
than one, and the polynomial covariance in every summand is exactly one. -/
theorem sum_heatHermite_boundary_le_mehler (N : Size) {l : ℝ} (hl : 0 < l) (hl₁ : l < 1)
    (x : ℝ) :
    (∑ k : Fin ((N : ℕ) + 1),
        ‖(heatHermite N 1 k).eval (x : ℂ)‖ ^ 2 / ellipticHermiteNormSq N k) ≤
      (l ^ (N : ℕ))⁻¹ * (Real.sqrt (1 - l ^ 2))⁻¹ *
        Real.exp ((N : ℝ) * (l * x ^ 2 / (1 + l))) := by
  have hc : ‖(l : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hl] using hl₁
  have hm := sum_heatHermite_diagonal_le_mehler N (l : ℂ) hc
    ((Real.sqrt l * x : ℝ) : ℂ) ((N : ℕ) + 1)
  rw [ellipticScalarQuadratic_real_scale hl hl₁, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hl] at hm
  have hpow : 0 < l ^ (N : ℕ) := pow_pos hl _
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hpow, mul_comm]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ‖(heatHermite N 1 k).eval (x : ℂ)‖ ^ 2 / ellipticHermiteNormSq N k)]
  apply le_trans _ hm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [heatHermite_real_scale_norm_sq N hl, mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (sq_nonneg _) (ellipticHermiteNormSq_pos _ _).le)
  exact pow_le_pow_of_le_one hl.le hl₁.le (by
    have hk' := Finset.mem_range.mp hk
    omega)

/-- Uniform subexponential bound for the actual finite Hermite kernel on
the closed semicircle interval with the potential weight. -/
theorem eventually_weighted_boundary_hermite_kernel_le_exp :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : Size in atTop, ∀ z ∈ arcsineInterval 2,
      (ellipticHermiteNormSq N (N : ℕ) *
        ∑ k : Fin ((N : ℕ) + 1), ‖(heatHermite N 1 k).eval z‖ ^ 2 / ellipticHermiteNormSq N k) *
        Real.exp (-2 * ((N : ℕ) : ℝ) * logPotential (semicircleMeasure 1) z) ≤
      Real.exp (ε * ((N : ℕ) : ℝ)) := by
  intro ε hε
  let l := Real.exp (-ε / 2)
  have hl : 0 < l := Real.exp_pos _
  have hl₁ : l < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlq : 0 < 1 - l ^ 2 := by nlinarith
  let M := (Real.sqrt (1 - l ^ 2))⁻¹
  have hM : 0 < M := inv_pos.mpr (Real.sqrt_pos.mpr hlq)
  have hsizeinv : Tendsto (fun N : Size => ((N : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_real_size_atTop
  have htM : Tendsto (fun N : Size => Real.log M / ((N : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hsizeinv.const_mul (Real.log M)
  have ht : Tendsto (fun N : Size =>
      (Real.log (ellipticHermiteNormSq N (N : ℕ)) + Real.log M) / ((N : ℕ) : ℝ))
      atTop (𝓝 (-1)) := by
    simpa only [add_div, add_zero] using tendsto_log_ellipticHermiteNormSq_top.add htM
  have hlarge : ∀ᶠ N : Size in atTop,
      (Real.log (ellipticHermiteNormSq N (N : ℕ)) + Real.log M) / ((N : ℕ) : ℝ) <
        -1 + ε / 2 := ht.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hlarge] with N hN z hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hx₂ : |x| ≤ 2 := abs_le.mpr hx
  have hsize : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
  have hNorm : 0 < ellipticHermiteNormSq N (N : ℕ) := ellipticHermiteNormSq_pos N _
  have hStirling : ellipticHermiteNormSq N (N : ℕ) * M ≤
      Real.exp ((-1 + ε / 2) * ((N : ℕ) : ℝ)) := by
    rw [← Real.exp_log (mul_pos hNorm hM), Real.exp_le_exp, Real.log_mul hNorm.ne' hM.ne']
    exact ((div_lt_iff₀ hsize).mp hN).le
  have hdamp : (l ^ (N : ℕ))⁻¹ = Real.exp (ε / 2 * ((N : ℕ) : ℝ)) := by
    dsimp [l]
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  have hquadratic : l * x ^ 2 / (1 + l) ≤ x ^ 2 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + l)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hl₁.le) (sq_nonneg x)]
  rw [logPotential_semicircle_one_real_eq x hx₂]
  calc
    _ ≤ (ellipticHermiteNormSq N (N : ℕ) * M) * (l ^ (N : ℕ))⁻¹ *
        Real.exp (((N : ℕ) : ℝ) * (l * x ^ 2 / (1 + l))) *
        Real.exp (-2 * ((N : ℕ) : ℝ) * (x ^ 2 / 4 - 1 / 2)) := by
      calc
        _ ≤ (ellipticHermiteNormSq N (N : ℕ) *
              ((l ^ (N : ℕ))⁻¹ * M *
                Real.exp (((N : ℕ) : ℝ) * (l * x ^ 2 / (1 + l))))) *
            Real.exp (-2 * ((N : ℕ) : ℝ) * (x ^ 2 / 4 - 1 / 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_heatHermite_boundary_le_mehler N hl hl₁ x) hNorm.le)
            (Real.exp_pos _).le
        _ = _ := by ring
    _ ≤ Real.exp ((-1 + ε / 2) * ((N : ℕ) : ℝ)) *
        Real.exp (ε / 2 * ((N : ℕ) : ℝ)) *
        Real.exp (((N : ℕ) : ℝ) * (x ^ 2 / 2)) *
        Real.exp (-2 * ((N : ℕ) : ℝ) * (x ^ 2 / 4 - 1 / 2)) := by
      rw [hdamp]
      gcongr
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end HeatFlow
