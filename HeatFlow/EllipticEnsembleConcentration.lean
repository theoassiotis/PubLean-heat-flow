module

public import HeatFlow.EllipticEnsembleLaplace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Moments.Basic

@[expose] public section
noncomputable section
open MeasureTheory Finset Matrix
open scoped ENNReal NNReal Matrix ComplexOrder
namespace HeatFlow

/-- A finite positive Gram determinant is bounded by the exponential of its excess trace. -/
theorem posSemidef_re_det_le_exp_trace_sub_card {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.PosSemidef) :
    G.det.re ≤ Real.exp (G.trace.re - Fintype.card n) := by
  have hd : G.det.re = ∏ i, hG.isHermitian.eigenvalues i := by
    rw [hG.isHermitian.det_eq_prod_eigenvalues]
    change (∏ i, Complex.ofReal (hG.isHermitian.eigenvalues i)).re = _
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have ht : G.trace.re = ∑ i, hG.isHermitian.eigenvalues i := by
    rw [hG.isHermitian.trace_eq_sum_eigenvalues]
    simp
  rw [hd, ht]
  have he : Real.exp ((∑ i, hG.isHermitian.eigenvalues i) - Fintype.card n) =
      ∏ i, Real.exp (hG.isHermitian.eigenvalues i - 1) := by
    rw [← Real.exp_sum]
    congr 1
    simp [Finset.sum_sub_distrib]
  rw [he]
  apply Finset.prod_le_prod₀
  · exact fun i _ => hG.eigenvalues_nonneg i
  · intro i hi
    have h := Real.add_one_le_exp (hG.isHermitian.eigenvalues i - 1)
    linarith

variable {n E : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace E]

omit [DecidableEq n] in
/-- Positivity of the actual weighted scalar Gram integral. -/
theorem weightedIntegralGram_posSemidef (μ : Measure E) (w : E → ℝ) (f : n → E → ℂ)
    (hw : ∀ u, 0 ≤ w u)
    (hI : ∀ i j, Integrable (fun u => (w u : ℂ) * (f i u * star (f j u))) μ) :
    (Matrix.of fun i j => ∫ u, (w u : ℂ) * (f i u * star (f j u)) ∂μ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change star (∫ u, (w u : ℂ) * (f j u * star (f i u)) ∂μ) =
      ∫ u, (w u : ℂ) * (f i u * star (f j u)) ∂μ
    change (starRingEnd ℂ) (∫ u, (w u : ℂ) * (f j u * star (f i u)) ∂μ) = _
    rw [← integral_conj]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    simp [mul_comm, mul_left_comm, mul_assoc]
  · intro x
    have hterm (i j : n) : Integrable
        (fun u => star (x i) * (((w u : ℂ) * (f i u * star (f j u))) * x j)) μ :=
      ((hI i j).mul_const _).const_mul _
    have he : star x ⬝ᵥ ((Matrix.of fun i j =>
        ∫ u, (w u : ℂ) * (f i u * star (f j u)) ∂μ) *ᵥ x) =
        ∫ u, (w u : ℂ) * ((∑ i, star (x i) * f i u) * star (∑ i, star (x i) * f i u)) ∂μ := by
      simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
      simp_rw [← integral_mul_const, ← integral_const_mul]
      simp_rw [← integral_finsetSum Finset.univ (fun j _ => hterm _ j)]
      rw [← integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum Finset.univ (fun j _ => hterm i j))]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      simp only [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [he]
    have hnorm (v : ℂ) : v * star v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.mul_conj', Complex.ofReal_pow]
    have hp (u : E) : (w u : ℂ) *
        ((∑ i, star (x i) * f i u) * star (∑ i, star (x i) * f i u)) =
        ((w u * ‖∑ i, star (x i) * f i u‖ ^ 2 : ℝ) : ℂ) := by
      rw [hnorm, Complex.ofReal_mul]
    simp_rw [hp]
    rw [integral_complex_ofReal]
    exact_mod_cast integral_nonneg (fun u => mul_nonneg (hw u) (sq_nonneg _))

/-- Positive real diagonal that normalizes all fixed-size Hermite basis norms. -/
def ellipticHermiteNormalizationDiagonal (N : Size) : Mat N :=
  Matrix.diagonal (fun k => ((Real.sqrt (ellipticHermiteNormSq N k) : ℝ) : ℂ)⁻¹)

/-- Hermitian normalization of the actual weighted Hermite Gram matrix. -/
def ellipticNormalizedWeightedGram (N : Size) (c : ℂ) (w : ℂ → ℝ) : Mat N :=
  ellipticHermiteNormalizationDiagonal N * ellipticWeightedHermiteGram N c w *
    (ellipticHermiteNormalizationDiagonal N)ᴴ

private theorem normalization_factor_square (N : Size) (k : ℕ) :
    (((Real.sqrt (ellipticHermiteNormSq N k) : ℝ) : ℂ)⁻¹) *
      star (((Real.sqrt (ellipticHermiteNormSq N k) : ℝ) : ℂ)⁻¹) =
        (ellipticHermiteNormSq N k : ℂ)⁻¹ := by
  have hs : (((Real.sqrt (ellipticHermiteNormSq N k) : ℝ) : ℂ)) ^ 2 =
      (ellipticHermiteNormSq N k : ℂ) := by
    exact_mod_cast Real.sq_sqrt (ellipticHermiteNormSq_pos N k).le
  simpa [pow_two] using congrArg (fun z : ℂ => z⁻¹) hs

/-- The determinant normalization is exactly the product of the squared Hermite norms. -/
theorem det_ellipticNormalizedWeightedGram (N : Size) (c : ℂ) (w : ℂ → ℝ) :
    (ellipticNormalizedWeightedGram N c w).det =
      (ellipticWeightedHermiteGram N c w).det /
        ∏ k : Fin (N : ℕ), (ellipticHermiteNormSq N k : ℂ) := by
  simp only [ellipticNormalizedWeightedGram, Matrix.det_mul, Matrix.det_conjTranspose]
  have hd : (ellipticHermiteNormalizationDiagonal N).det *
      star (ellipticHermiteNormalizationDiagonal N).det =
      (∏ k : Fin (N : ℕ), (ellipticHermiteNormSq N k : ℂ))⁻¹ := by
    simp only [ellipticHermiteNormalizationDiagonal, Matrix.det_diagonal]
    rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [normalization_factor_square]
    rw [Finset.prod_inv_distrib]
  calc
    _ = (ellipticWeightedHermiteGram N c w).det *
        ((ellipticHermiteNormalizationDiagonal N).det * star (ellipticHermiteNormalizationDiagonal N).det) := by ring
    _ = _ := by rw [hd]; rfl

/-- Normalized diagonal entries are the weighted scalar moments divided by the exact squared norm. -/
theorem ellipticNormalizedWeightedGram_apply_diag (N : Size) (c : ℂ) (w : ℂ → ℝ)
    (k : Fin (N : ℕ)) :
    ellipticNormalizedWeightedGram N c w k k =
      (ellipticWeightedHermiteGram N c w k k) / (ellipticHermiteNormSq N k : ℂ) := by
  simp only [ellipticNormalizedWeightedGram, ellipticHermiteNormalizationDiagonal,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply]
  rw [mul_assoc]
  calc
    _ = (ellipticWeightedHermiteGram N c w k k) *
        ((((Real.sqrt (ellipticHermiteNormSq N k) : ℝ) : ℂ)⁻¹) *
          star (((Real.sqrt (ellipticHermiteNormSq N k) : ℝ) : ℂ)⁻¹)) := by ring
    _ = _ := by rw [normalization_factor_square]; rfl

/-- Nonnegative bounded coordinate weights give a positive semidefinite normalized Gram matrix. -/
theorem ellipticNormalizedWeightedGram_posSemidef (N : Size) (c : ℂ) (w : ℂ → ℝ)
    (hw : Measurable w) (hw0 : ∀ u, 0 ≤ w u) (M : ℝ) (hM : ∀ u, ‖w u‖ ≤ M) :
    (ellipticNormalizedWeightedGram N c w).PosSemidef := by
  have hG : (ellipticWeightedHermiteGram N c w).PosSemidef := by
    apply weightedIntegralGram_posSemidef (ellipticParticleReference N c) w
      (fun k : Fin (N : ℕ) => (heatHermite N c k).eval) hw0
    intro i j
    apply (integrable_ellipticScalarGaussian_polynomial_mul_star _ _ _ _).bdd_mul
    · exact (Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun u => by simpa only [Complex.norm_real] using hM u)
  exact hG.mul_mul_conjTranspose_same (ellipticHermiteNormalizationDiagonal N)

/-- Real scalar form of the weighted diagonal moment. -/
theorem ellipticWeightedHermiteGram_apply_diag (N : Size) (c : ℂ) (w : ℂ → ℝ)
    (k : Fin (N : ℕ)) :
    ellipticWeightedHermiteGram N c w k k =
      ((∫ u, w u * ‖(heatHermite N c k).eval u‖ ^ 2 ∂ellipticParticleReference N c : ℝ) : ℂ) := by
  change (∫ u, (w u : ℂ) * ((heatHermite N c k).eval u *
    star ((heatHermite N c k).eval u)) ∂ellipticParticleReference N c) = _
  have he (u : ℂ) : (w u : ℂ) * ((heatHermite N c k).eval u * star ((heatHermite N c k).eval u)) =
      ((w u * ‖(heatHermite N c k).eval u‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj', Complex.ofReal_pow]
  simp_rw [he]
  exact integral_complex_ofReal

/-- The explicit finite center of the sum linear statistic. -/
def ellipticHermiteLinearCenter (N : Size) (c : ℂ) (f : ℂ → ℝ) : ℝ :=
  ∑ k : Fin (N : ℕ), (∫ u, f u * ‖(heatHermite N c k).eval u‖ ^ 2
    ∂ellipticParticleReference N c) / ellipticHermiteNormSq N k

theorem trace_ellipticNormalizedWeightedGram (N : Size) (c : ℂ) (w : ℂ → ℝ) :
    (ellipticNormalizedWeightedGram N c w).trace = (ellipticHermiteLinearCenter N c w : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, ellipticHermiteLinearCenter, ellipticNormalizedWeightedGram_apply_diag,
    ellipticWeightedHermiteGram_apply_diag, Complex.ofReal_sum, Complex.ofReal_div]

/-- Exponential-moment bound by the exact finite weighted scalar trace. -/
theorem integral_ellipticEnsemble_exp_sum_le_trace (N : Size) (c : ℂ) (f : ℂ → ℝ)
    (hf : Measurable f) (M : ℝ) (hM : ∀ u, ‖f u‖ ≤ M) (t : ℝ) :
    (∫ x : Fin (N : ℕ) → ℂ, Real.exp (t * ∑ i, f (x i)) ∂ellipticPolynomialEnsemble N c) ≤
      Real.exp (ellipticHermiteLinearCenter N c (fun u => Real.exp (t * f u)) - (N : ℕ)) := by
  have hweight : Measurable (fun u => Real.exp (t * f u)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hf)
  have hb (u : ℂ) : ‖Real.exp (t * f u)‖ ≤ Real.exp (|t| * M) := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      t * f u ≤ |t * f u| := le_abs_self _
      _ = |t| * |f u| := abs_mul _ _
      _ ≤ |t| * M := mul_le_mul_of_nonneg_left (hM u) (abs_nonneg t)
  have hPSD := ellipticNormalizedWeightedGram_posSemidef N c (fun u => Real.exp (t * f u))
    hweight (fun _ => (Real.exp_pos _).le) _ hb
  have hdet := congrArg Complex.re (integral_ellipticEnsemble_exp_sum N c f hf M hM t)
  rw [← det_ellipticNormalizedWeightedGram] at hdet
  have hbound := posSemidef_re_det_le_exp_trace_sub_card hPSD
  rw [trace_ellipticNormalizedWeightedGram, Complex.ofReal_re, Fintype.card_fin] at hbound
  simpa only [Complex.ofReal_re] using hdet.trans_le hbound

private theorem integrable_heatHermite_norm_sq (N : Size) (c : ℂ) (k : ℕ) :
    Integrable (fun u => ‖(heatHermite N c k).eval u‖ ^ 2) (ellipticParticleReference N c) := by
  have h := (integrable_ellipticScalarGaussian_polynomial_mul_star
    (1 / (N : ℝ)) (c / (N : ℂ)) (heatHermite N c k) (heatHermite N c k)).norm
  simpa only [ellipticParticleReference, norm_mul, norm_star, ← pow_two] using h

/-- Exact scalar norm used to center the finite Laplace transform. -/
theorem integral_ellipticParticleReference_heatHermite_norm_sq (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) (k : ℕ) :
    (∫ u, ‖(heatHermite N c k).eval u‖ ^ 2 ∂ellipticParticleReference N c) =
      ellipticHermiteNormSq N k := by
  have h := integral_ellipticParticleReference_heatHermite N c hc k k
  have he (u : ℂ) : (heatHermite N c k).eval u * star ((heatHermite N c k).eval u) =
      ((‖(heatHermite N c k).eval u‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj', Complex.ofReal_pow]
  simp_rw [he] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective (by simpa using h)

private theorem integrable_bounded_heatHermite_norm_sq (N : Size) (c : ℂ) (k : ℕ)
    (f : ℂ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ u, ‖f u‖ ≤ M) :
    Integrable (fun u => f u * ‖(heatHermite N c k).eval u‖ ^ 2) (ellipticParticleReference N c) :=
  (integrable_heatHermite_norm_sq N c k).bdd_mul hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hM)

/-- Elementary quadratic exponential bound on a bounded real input. -/
theorem exp_mul_le_one_add_mul_add_sq (f t M : ℝ) (hM : |f| ≤ M) (ht : |t| * M ≤ 1) :
    Real.exp (t * f) ≤ 1 + t * f + t ^ 2 * M ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg f).trans hM
  have ha : ‖t * f‖ ≤ |t| * M := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hM (abs_nonneg t)
  have hexp := Real.norm_exp_sub_one_sub_id_le (ha.trans ht)
  have hf2 : f ^ 2 ≤ M ^ 2 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg f) hM, sq_abs f]
  have hab2 : ‖t * f‖ ^ 2 ≤ t ^ 2 * M ^ 2 := by
    calc
      ‖t * f‖ ^ 2 = t ^ 2 * f ^ 2 := by simp [norm_mul, Real.norm_eq_abs, mul_pow, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_left hf2 (sq_nonneg t)
  have he : Real.exp (t * f) - 1 - t * f ≤ ‖t * f‖ ^ 2 :=
    (le_abs_self _).trans hexp
  linarith

private theorem scalar_heatHermite_exp_integral_le (N : Size) (c : ℂ) (hc : ‖c‖ < 1) (k : ℕ)
    (f : ℂ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ u, ‖f u‖ ≤ M)
    (t : ℝ) (ht : |t| * M ≤ 1) :
    (∫ u, Real.exp (t * f u) * ‖(heatHermite N c k).eval u‖ ^ 2 ∂ellipticParticleReference N c) ≤
      ellipticHermiteNormSq N k +
        t * (∫ u, f u * ‖(heatHermite N c k).eval u‖ ^ 2 ∂ellipticParticleReference N c) +
          t ^ 2 * M ^ 2 * ellipticHermiteNormSq N k := by
  have hnorm := integrable_heatHermite_norm_sq N c k
  have hF := integrable_bounded_heatHermite_norm_sq N c k f hf M hM
  have hweight : Measurable (fun u => Real.exp (t * f u)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hf)
  have hb (u : ℂ) : ‖Real.exp (t * f u)‖ ≤ Real.exp (|t| * M) := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self (t * f u)).trans
      (by simpa only [abs_mul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left (hM u) (abs_nonneg t)))
  have hL := integrable_bounded_heatHermite_norm_sq N c k _ hweight _ hb
  have hA : Integrable (fun u => ‖(heatHermite N c k).eval u‖ ^ 2 +
      t * (f u * ‖(heatHermite N c k).eval u‖ ^ 2)) (ellipticParticleReference N c) :=
    hnorm.add (hF.const_mul t)
  have hR : Integrable (fun u => ‖(heatHermite N c k).eval u‖ ^ 2 +
      t * (f u * ‖(heatHermite N c k).eval u‖ ^ 2) +
        t ^ 2 * M ^ 2 * ‖(heatHermite N c k).eval u‖ ^ 2) (ellipticParticleReference N c) :=
    hA.add (hnorm.const_mul (t ^ 2 * M ^ 2))
  have hi := integral_mono hL hR (fun u => by
    have h := mul_le_mul_of_nonneg_right
      (exp_mul_le_one_add_mul_add_sq (f u) t M (hM u) ht)
      (sq_nonneg ‖(heatHermite N c k).eval u‖)
    nlinarith)
  rw [integral_add hA (hnorm.const_mul (t ^ 2 * M ^ 2)),
    integral_add hnorm (hF.const_mul t), integral_const_mul, integral_const_mul,
    integral_ellipticParticleReference_heatHermite_norm_sq N c hc k] at hi
  exact hi

/-- The weighted trace has the exact quadratic bound around its finite Hermite center. -/
theorem ellipticHermiteLinearCenter_exp_le (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (f : ℂ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ u, ‖f u‖ ≤ M)
    (t : ℝ) (ht : |t| * M ≤ 1) :
    ellipticHermiteLinearCenter N c (fun u => Real.exp (t * f u)) ≤
      (N : ℕ) + t * ellipticHermiteLinearCenter N c f + (N : ℕ) * t ^ 2 * M ^ 2 := by
  have hk (k : Fin (N : ℕ)) :
      (∫ u, Real.exp (t * f u) * ‖(heatHermite N c k).eval u‖ ^ 2 ∂ellipticParticleReference N c) /
        ellipticHermiteNormSq N k ≤
        1 + t * ((∫ u, f u * ‖(heatHermite N c k).eval u‖ ^ 2 ∂ellipticParticleReference N c) /
          ellipticHermiteNormSq N k) + t ^ 2 * M ^ 2 := by
    calc
      _ ≤ (ellipticHermiteNormSq N k +
          t * (∫ u, f u * ‖(heatHermite N c k).eval u‖ ^ 2 ∂ellipticParticleReference N c) +
            t ^ 2 * M ^ 2 * ellipticHermiteNormSq N k) / ellipticHermiteNormSq N k :=
        div_le_div_of_nonneg_right (scalar_heatHermite_exp_integral_le N c hc k f hf M hM t ht)
          (ellipticHermiteNormSq_pos N k).le
      _ = _ := by field_simp [(ellipticHermiteNormSq_pos N k).ne']
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin (N : ℕ)))) => hk k)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  simpa only [ellipticHermiteLinearCenter, mul_assoc, mul_one] using hsum

/-- Centered finite-N MGF estimate: the constant is independent of ellipticity c. -/
theorem integral_ellipticEnsemble_exp_centered_sum_le (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (f : ℂ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ u, ‖f u‖ ≤ M)
    (t : ℝ) (ht : |t| * M ≤ 1) :
    (∫ x : Fin (N : ℕ) → ℂ,
      Real.exp (t * ((∑ i, f (x i)) - ellipticHermiteLinearCenter N c f))
      ∂ellipticPolynomialEnsemble N c) ≤ Real.exp ((N : ℕ) * t ^ 2 * M ^ 2) := by
  have he (x : Fin (N : ℕ) → ℂ) :
      Real.exp (t * ((∑ i, f (x i)) - ellipticHermiteLinearCenter N c f)) =
      Real.exp (-(t * ellipticHermiteLinearCenter N c f)) * Real.exp (t * ∑ i, f (x i)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul]
  calc
    _ ≤ Real.exp (-(t * ellipticHermiteLinearCenter N c f)) *
        Real.exp (ellipticHermiteLinearCenter N c (fun u => Real.exp (t * f u)) - (N : ℕ)) :=
      mul_le_mul_of_nonneg_left (integral_ellipticEnsemble_exp_sum_le_trace N c f hf M hM t)
        (Real.exp_pos _).le
    _ ≤ Real.exp (-(t * ellipticHermiteLinearCenter N c f)) *
        Real.exp (t * ellipticHermiteLinearCenter N c f + (N : ℕ) * t ^ 2 * M ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      have h := ellipticHermiteLinearCenter_exp_le N c hc f hf M hM t ht
      linarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The centered exponential is integrable under the actual finite ensemble. -/
theorem integrable_ellipticEnsemble_exp_centered_sum (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (f : ℂ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ u, ‖f u‖ ≤ M) (t : ℝ) :
    Integrable (fun x : Fin (N : ℕ) → ℂ =>
      Real.exp (t * ((∑ i, f (x i)) - ellipticHermiteLinearCenter N c f)))
      (ellipticPolynomialEnsemble N c) := by
  have h := (integrable_ellipticEnsemble_exp_sum N c hc f hf M hM t).const_mul
    (Real.exp (-(t * ellipticHermiteLinearCenter N c f)))
  have he (x : Fin (N : ℕ) → ℂ) : Real.exp (t * ((∑ i, f (x i)) - ellipticHermiteLinearCenter N c f)) =
      Real.exp (-(t * ellipticHermiteLinearCenter N c f)) * Real.exp (t * ∑ i, f (x i)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact h

/-- Literal finite-N one-sided Chernoff tail centered at the exact scalar Hermite trace. -/
theorem ellipticEnsemble_upper_tail_le (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (f : ℂ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ u, ‖f u‖ ≤ M)
    (ε t : ℝ) (ht0 : 0 ≤ t) (ht : |t| * M ≤ 1) :
    (ellipticPolynomialEnsemble N c).real
      {x | (N : ℕ) * ε ≤ (∑ i, f (x i)) - ellipticHermiteLinearCenter N c f} ≤
      Real.exp ((N : ℕ) * (-t * ε + t ^ 2 * M ^ 2)) := by
  let := ellipticPolynomialEnsemble_isProbabilityMeasure N c hc
  have h := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ := ellipticPolynomialEnsemble N c)
    (X := fun x : Fin (N : ℕ) → ℂ => (∑ i, f (x i)) - ellipticHermiteLinearCenter N c f)
    ((N : ℕ) * ε) ht0 (integrable_ellipticEnsemble_exp_centered_sum N c hc f hf M hM t)
  change (ellipticPolynomialEnsemble N c).real _ ≤
    Real.exp (-t * ((N : ℕ) * ε)) *
      (∫ x : Fin (N : ℕ) → ℂ,
        Real.exp (t * ((∑ i, f (x i)) - ellipticHermiteLinearCenter N c f))
        ∂ellipticPolynomialEnsemble N c) at h
  calc
    _ ≤ _ := h
    _ ≤ Real.exp (-t * ((N : ℕ) * ε)) * Real.exp ((N : ℕ) * t ^ 2 * M ^ 2) :=
      mul_le_mul_of_nonneg_left
        (integral_ellipticEnsemble_exp_centered_sum_le N c hc f hf M hM t ht) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Uniform exponential upper-tail decay for every bounded measurable test function.
The positive rate depends only on the test bound and the requested deviation. -/
theorem ellipticEnsemble_upper_tail_exists_rate (f : ℂ → ℝ) (hf : Measurable f)
    (M : ℝ) (hM0 : 0 < M) (hM : ∀ u, ‖f u‖ ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (N : Size) (c : ℂ), ‖c‖ < 1 →
      (ellipticPolynomialEnsemble N c).real
        {x | (N : ℕ) * ε ≤ (∑ i, f (x i)) - ellipticHermiteLinearCenter N c f} ≤
        Real.exp (-b * (N : ℕ)) := by
  let t := min (ε / (2 * M ^ 2)) (1 / M)
  have htpos : 0 < t := lt_min (div_pos hε (by positivity)) (div_pos zero_lt_one hM0)
  have htM : |t| * M ≤ 1 := by
    rw [abs_of_pos htpos]
    calc
      t * M ≤ (1 / M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM0.le
      _ = 1 := by field_simp
  have htM2 : t * M ^ 2 ≤ ε / 2 := by
    calc
      t * M ^ 2 ≤ (ε / (2 * M ^ 2)) * M ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg M)
      _ = ε / 2 := by field_simp
  refine ⟨t * ε / 2, by positivity, ?_⟩
  intro N c hc
  apply (ellipticEnsemble_upper_tail_le N c hc f hf M hM ε t htpos.le htM).trans
  apply Real.exp_le_exp.mpr
  have hq : -t * ε + t ^ 2 * M ^ 2 ≤ -(t * ε / 2) := by
    have h := mul_le_mul_of_nonneg_left htM2 htpos.le
    nlinarith
  have h := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ (N : ℕ) by positivity)
  nlinarith

theorem ellipticHermiteLinearCenter_neg (N : Size) (c : ℂ) (f : ℂ → ℝ) :
    ellipticHermiteLinearCenter N c (fun u => -f u) = -ellipticHermiteLinearCenter N c f := by
  simp only [ellipticHermiteLinearCenter, neg_mul, integral_neg, neg_div,
    Finset.sum_neg_distrib]

/-- Two-sided uniform exponential concentration around the explicit finite Hermite center. -/
theorem ellipticEnsemble_abs_tail_exists_rate (f : ℂ → ℝ) (hf : Measurable f)
    (M : ℝ) (hM0 : 0 < M) (hM : ∀ u, ‖f u‖ ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (N : Size) (c : ℂ), ‖c‖ < 1 →
      (ellipticPolynomialEnsemble N c).real
        {x | (N : ℕ) * ε ≤ |(∑ i, f (x i)) - ellipticHermiteLinearCenter N c f|} ≤
        2 * Real.exp (-b * (N : ℕ)) := by
  obtain ⟨b₁, hb₁, h₁⟩ := ellipticEnsemble_upper_tail_exists_rate f hf M hM0 hM ε hε
  obtain ⟨b₂, hb₂, h₂⟩ := ellipticEnsemble_upper_tail_exists_rate (fun u => -f u) hf.neg
    M hM0 (fun u => by simpa only [norm_neg] using hM u) ε hε
  refine ⟨min b₁ b₂, lt_min hb₁ hb₂, ?_⟩
  intro N c hc
  let := ellipticPolynomialEnsemble_isProbabilityMeasure N c hc
  have he (x : Fin (N : ℕ) → ℂ) :
      (∑ i, -f (x i)) - ellipticHermiteLinearCenter N c (fun u => -f u) =
      -((∑ i, f (x i)) - ellipticHermiteLinearCenter N c f) := by
    rw [Finset.sum_neg_distrib, ellipticHermiteLinearCenter_neg]
    ring
  have hs : {x : Fin (N : ℕ) → ℂ | (N : ℕ) * ε ≤
        |(∑ i, f (x i)) - ellipticHermiteLinearCenter N c f|} =
      {x | (N : ℕ) * ε ≤ (∑ i, f (x i)) - ellipticHermiteLinearCenter N c f} ∪
        {x | (N : ℕ) * ε ≤ (∑ i, -f (x i)) - ellipticHermiteLinearCenter N c (fun u => -f u)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, he, le_abs]
  rw [hs]
  calc
    _ ≤ (ellipticPolynomialEnsemble N c).real
        {x | (N : ℕ) * ε ≤ (∑ i, f (x i)) - ellipticHermiteLinearCenter N c f} +
        (ellipticPolynomialEnsemble N c).real
        {x | (N : ℕ) * ε ≤ (∑ i, -f (x i)) - ellipticHermiteLinearCenter N c (fun u => -f u)} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-b₁ * (N : ℕ)) + Real.exp (-b₂ * (N : ℕ)) := add_le_add (h₁ N c hc) (h₂ N c hc)
    _ ≤ Real.exp (-min b₁ b₂ * (N : ℕ)) + Real.exp (-min b₁ b₂ * (N : ℕ)) := by
      apply add_le_add <;> apply Real.exp_le_exp.mpr
      · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity)
      · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity)
    _ = _ := by ring

end HeatFlow
