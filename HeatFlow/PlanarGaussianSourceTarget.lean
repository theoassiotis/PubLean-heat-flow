module

public import HeatFlow.PlanarGaussianSourceSpectral
public import HeatFlow.Statements

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Restore positive variance and a moving scalar shift from the literal variance-one planar heat law. -/
theorem ae_source_covarianceHeat_weakly_of_variance_one
    (hplanar : ∀ (A : RandomMatrixSequence Ω) (c₀ c₁ : ℂ),
      (∀ N : Size, EllipticGaussian P N 1 c₀ (A N)) → ‖c₀‖ < 1 → ‖c₁‖ < 1 →
      ∀ᵐ ω ∂P, Weakly atTop (fun N => zeroMeasure N (covarianceHeat N c₀ c₁ (A N ω).charpoly))
        (ellipticMeasure 1 c₁))
    (X : RandomMatrixSequence Ω) (S : ℝ) (c₀ c₁ : ℂ) (hS : 0 < S)
    (hc₀ : ‖c₀‖ < S) (hc₁ : ‖c₁‖ < S)
    (hX : ∀ N : Size, EllipticGaussian P N S c₀ (X N))
    (bN : Size → ℂ) (b : ℂ) (hb : Tendsto bN atTop (𝓝 b)) :
    ∀ᵐ ω ∂P, Weakly atTop
      (fun N => zeroMeasure N (covarianceHeat N c₀ c₁ (bN N • (1 : Mat N) + X N ω).charpoly))
      (translate b (ellipticMeasure S c₁)) := by
  let r : ℝ := Real.sqrt S
  let u : ℂ := ((r : ℂ))⁻¹
  let W : RandomMatrixSequence Ω := fun N ω => u • X N ω
  have hr : 0 < r := Real.sqrt_pos.mpr hS
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrsq : r ^ 2 = S := Real.sq_sqrt hS.le
  have hvar : Complex.normSq u * S = 1 := by
    simp only [u, Complex.normSq_eq_norm_sq, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, inv_pow, hrsq]
    exact inv_mul_cancel₀ hS.ne'
  have hstrict (c : ℂ) (hc : ‖c‖ < S) : ‖u ^ 2 * c‖ < 1 := by
    rw [norm_mul, norm_pow]
    simp only [u, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, inv_pow, hrsq]
    rw [← div_eq_inv_mul]
    exact (div_lt_one hS).mpr hc
  have hW (N : Size) : EllipticGaussian P N 1 (u ^ 2 * c₀) (W N) := by
    have he : W N = (fun ω i j => u * X N ω i j) := by funext ω i j; rfl
    rw [he]
    simpa only [hvar] using (hX N).smul u
  have hdiv (c : ℂ) : c / (r : ℂ) ^ 2 = u ^ 2 * c := by dsimp [u]; field_simp
  have hlimScale : (ellipticMeasure 1 (u ^ 2 * c₁)).map (fun z : ℂ => (r : ℂ) * z) =
      ellipticMeasure S c₁ := by
    have hcback : (r : ℂ) ^ 2 * (u ^ 2 * c₁) = c₁ := by dsimp [u]; field_simp
    have h := ellipticMeasure_scale 1 (u ^ 2 * c₁) zero_lt_one (hstrict c₁ hc₁) r hr
    rw [mul_one, hrsq, hcback] at h
    exact h
  have hlim : (ellipticMeasure 1 (u ^ 2 * c₁)).map (fun z : ℂ => b + (r : ℂ) * z) =
      translate b (ellipticMeasure S c₁) := by
    rw [← hlimScale, translate, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  filter_upwards [hplanar W (u ^ 2 * c₀) (u ^ 2 * c₁) hW (hstrict c₀ hc₀) (hstrict c₁ hc₁)] with ω hω
  have hm := hω.moving_affine
    (fun N => isProbabilityMeasure_zeroMeasure_heat_charpoly N
      ((u ^ 2 * c₀) - (u ^ 2 * c₁)) (W N ω))
    (ellipticMeasure_probability 1 (u ^ 2 * c₁) zero_lt_one (hstrict c₁ hc₁)) hb
    (tendsto_const_nhds (x := (r : ℂ)))
  have he (N : Size) :
      zeroMeasure N (covarianceHeat N c₀ c₁ (bN N • (1 : Mat N) + X N ω).charpoly) =
      (zeroMeasure N (covarianceHeat N (u ^ 2 * c₀) (u ^ 2 * c₁) (W N ω).charpoly)).map
        (fun z => bN N + (r : ℂ) * z) := by
    have h := zeroMeasure_covarianceHeat_charpoly_affine N (W N ω) c₀ c₁ (r : ℂ) (bN N) hrC
    have hscalar : Matrix.scalar (Fin (N : ℕ)) (bN N) = bN N • (1 : Mat N) := by
      ext i j
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    have hmat : Matrix.scalar (Fin (N : ℕ)) (bN N) + (r : ℂ) • W N ω =
        bN N • (1 : Mat N) + X N ω := by
      simp only [hscalar, W, smul_smul, u, mul_inv_cancel₀ hrC, one_smul]
    rw [hmat, hdiv, hdiv] at h
    exact h
  simpa only [← he, hlim] using hm

/-- The complete Theorem1.1 target follows from literal variance-one Proposition4.1;
the actual unheated source convergence has already been proved independently. -/
theorem theorem11Target_of_variance_one_planar
    (hplanar : ∀ (A : RandomMatrixSequence Ω) (c₀ c₁ : ℂ),
      (∀ N : Size, EllipticGaussian P N 1 c₀ (A N)) → ‖c₀‖ < 1 → ‖c₁‖ < 1 →
      ∀ᵐ ω ∂P, Weakly atTop (fun N => zeroMeasure N (covarianceHeat N c₀ c₁ (A N ω).charpoly))
        (ellipticMeasure 1 c₁))
    [IsProbabilityMeasure P] (s s₀ : ℝ) (d κ₀ κ₁ : ℂ)
    (Y Z₀ Z₁ : RandomMatrixSequence Ω) (bN : Size → ℂ) (b : ℂ) :
    Draft.theorem11Target P s s₀ d κ₀ κ₁ Y Z₀ Z₁ bN b := by
  unfold Draft.theorem11Target
  intro hs hs₀ hd hκ₀ hκ₁ hY hZ₀ hZ₁ hind hc₀ hc₁ hb
  dsimp only
  have hsum (N : Size) : EllipticGaussian P N (s₀ + s) (d + κ₀)
      (fun ω => Y N ω + Z₀ N ω) := hind.gaussian_add_left N (hY N) (hZ₀ N)
  have hheat := ae_source_covarianceHeat_weakly_of_variance_one hplanar
    (fun N ω => Y N ω + Z₀ N ω) (s₀ + s) (d + κ₀) (d + κ₁) (by linarith) hc₀ hc₁ hsum bN b hb
  have hspectral := ae_theorem11_source_eigenvalueMeasure_weakly s s₀ d κ₁ Y Z₀ Z₁
    hs hs₀ hY hZ₁ hind hc₁ bN b hb
  filter_upwards [hheat, hspectral] with ω hh hspectrum
  exact ⟨by simpa only [add_assoc] using hh, hspectrum⟩

end HeatFlow
