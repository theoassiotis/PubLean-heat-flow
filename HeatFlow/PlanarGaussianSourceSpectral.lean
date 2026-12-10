module

public import HeatFlow.EllipticSpectralWeakLimit
public import HeatFlow.GaussianAffine
public import HeatFlow.GaussianFamilies
public import HeatFlow.EllipticMeasureAffine
public import HeatFlow.ZeroMeasureAffine
public import HeatFlow.MovingAffine

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Restore every positive total variance from the actual variance-one elliptic law. -/
theorem ae_elliptic_eigenvalueMeasure_weakly_variance (X : RandomMatrixSequence Ω)
    (S : ℝ) (c : ℂ) (hS : 0 < S) (hc : ‖c‖ < S)
    (hX : ∀ N : Size, EllipticGaussian P N S c (X N)) :
    ∀ᵐ ω ∂P, Weakly atTop (fun N => eigenvalueMeasure N (X N ω)) (ellipticMeasure S c) := by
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
  have hc' : ‖u ^ 2 * c‖ < 1 := by
    rw [norm_mul, norm_pow]
    simp only [u, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, inv_pow, hrsq]
    rw [← div_eq_inv_mul]
    exact (div_lt_one hS).mpr hc
  have hW (N : Size) : EllipticGaussian P N 1 (u ^ 2 * c) (W N) := by
    have he : W N = (fun ω i j => u * X N ω i j) := by
      funext ω i j
      rfl
    rw [he]
    simpa only [hvar] using (hX N).smul u
  have hlim : (ellipticMeasure 1 (u ^ 2 * c)).map (fun z : ℂ => (r : ℂ) * z) = ellipticMeasure S c := by
    have hcback : (r : ℂ) ^ 2 * (u ^ 2 * c) = c := by dsimp [u]; field_simp
    have h := ellipticMeasure_scale 1 (u ^ 2 * c) zero_lt_one hc' r hr
    rw [mul_one, hrsq, hcback] at h
    exact h
  filter_upwards [ae_elliptic_eigenvalueMeasure_weakly W (u ^ 2 * c) hc' hW] with ω hω
  have hm := hω.map (show Continuous (fun z : ℂ => (r : ℂ) * z) from continuous_const.mul continuous_id)
  have he (N : Size) : (eigenvalueMeasure N (W N ω)).map (fun z : ℂ => (r : ℂ) * z) =
      eigenvalueMeasure N (X N ω) := by
    have h := eigenvalueMeasure_affine N (W N ω) (r : ℂ) 0
    have hmat : Matrix.scalar (Fin (N : ℕ)) (0 : ℂ) + (r : ℂ) • W N ω = X N ω := by
      simp only [map_zero, zero_add, W, smul_smul, u, mul_inv_cancel₀ hrC, one_smul]
    rw [hmat] at h
    simpa only [zero_add] using h.symm
  simpa only [he, hlim] using hm

private theorem scalar_eq_smul_one (N : Size) (b : ℂ) :
    Matrix.scalar (Fin (N : ℕ)) b = b • (1 : Mat N) := by
  ext i j
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Moving scalar shifts preserve the full positive-variance actual planar spectral limit. -/
theorem ae_elliptic_eigenvalueMeasure_weakly_shift (X : RandomMatrixSequence Ω)
    (S : ℝ) (c : ℂ) (hS : 0 < S) (hc : ‖c‖ < S)
    (hX : ∀ N : Size, EllipticGaussian P N S c (X N))
    (bN : Size → ℂ) (b : ℂ) (hb : Tendsto bN atTop (𝓝 b)) :
    ∀ᵐ ω ∂P, Weakly atTop
      (fun N => eigenvalueMeasure N (bN N • (1 : Mat N) + X N ω))
      (translate b (ellipticMeasure S c)) := by
  filter_upwards [ae_elliptic_eigenvalueMeasure_weakly_variance X S c hS hc hX] with ω hω
  have ht := hω.moving_translate (fun N => isProbabilityMeasure_eigenvalueMeasure N (X N ω))
    (ellipticMeasure_probability S c hS hc) hb
  have he (N : Size) : eigenvalueMeasure N (bN N • (1 : Mat N) + X N ω) =
      translate (bN N) (eigenvalueMeasure N (X N ω)) := by
    have h := eigenvalueMeasure_affine N (X N ω) 1 (bN N)
    simpa only [scalar_eq_smul_one, one_smul, one_mul, translate] using h
  simpa only [he] using ht

/-- The actual second convergence in Theorem 1.1 under the whole-family independence. -/
theorem ae_theorem11_source_eigenvalueMeasure_weakly
    (s s₀ : ℝ) (d κ₁ : ℂ) (Y Z₀ Z₁ : RandomMatrixSequence Ω)
    (hs : 0 < s) (hs₀ : 0 ≤ s₀)
    (hY : ∀ N, EllipticGaussian P N s₀ d (Y N))
    (hZ₁ : ∀ N, EllipticGaussian P N s κ₁ (Z₁ N))
    (hind : SourcePerturbationsIndependent P Y Z₀ Z₁) (hc₁ : ‖d + κ₁‖ < s₀ + s)
    (bN : Size → ℂ) (b : ℂ) (hb : Tendsto bN atTop (𝓝 b)) :
    ∀ᵐ ω ∂P, Weakly atTop
      (fun N => eigenvalueMeasure N (bN N • (1 : Mat N) + Y N ω + Z₁ N ω))
      (translate b (ellipticMeasure (s₀ + s) (d + κ₁))) := by
  have hsum (N : Size) : EllipticGaussian P N (s₀ + s) (d + κ₁)
      (fun ω => Y N ω + Z₁ N ω) := hind.gaussian_add_right N (hY N) (hZ₁ N)
  have h := ae_elliptic_eigenvalueMeasure_weakly_shift (fun N ω => Y N ω + Z₁ N ω)
    (s₀ + s) (d + κ₁) (by linarith) hc₁ hsum bN b hb
  simpa only [add_assoc] using h

end HeatFlow
