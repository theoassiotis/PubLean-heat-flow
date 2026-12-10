module

public import HeatFlow.EllipticProjectionKernel

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ENNReal NNReal
namespace HeatFlow

variable {n E : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace E]

omit [MeasurableSpace E] in
private theorem double_permutation_gram (G : Matrix n n ℂ) :
    (∑ s : Equiv.Perm n, ∑ t : Equiv.Perm n,
      (((Equiv.Perm.sign s : ℤ) : ℂ) * ((Equiv.Perm.sign t : ℤ) : ℂ)) * ∏ i, G (s i) (t i)) =
      (Fintype.card n).factorial * G.det := by
  have hrow (s : Equiv.Perm n) :
      (∑ t : Equiv.Perm n, ((Equiv.Perm.sign t : ℤ) : ℂ) * ∏ i, G (s i) (t i)) =
        (G.submatrix s id).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  have hsquare (s : Equiv.Perm n) :
      (((Equiv.Perm.sign s : ℤ) : ℂ) * ((Equiv.Perm.sign s : ℤ) : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h]
  calc
    _ = ∑ s : Equiv.Perm n, ((Equiv.Perm.sign s : ℤ) : ℂ) * (G.submatrix s id).det := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [← hrow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      ring
    _ = _ := by
      simp_rw [Matrix.det_permute]
      simp only [← mul_assoc, hsquare, one_mul]
      simp [Fintype.card_perm, nsmul_eq_mul]

omit [MeasurableSpace E] in
private theorem weighted_determinant_expansion (w : E → ℂ) (f : n → E → ℂ) (z : n → E) :
    (∏ i, w (z i)) * ((basisEvaluationMatrix f z).det * star (basisEvaluationMatrix f z).det) =
      ∑ s : Equiv.Perm n, ∑ t : Equiv.Perm n,
        (((Equiv.Perm.sign s : ℤ) : ℂ) * ((Equiv.Perm.sign t : ℤ) : ℂ)) *
          ∏ i, (w (z i) * (f (s i) (z i) * star (f (t i) (z i)))) := by
  rw [det_basisEvaluationMatrix, star_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [star_mul, star_intCast, basisPermutationProduct, star_prod,
    Finset.prod_mul_distrib]
  ring

/-- Finite Andreief identity with an actual coordinate weight and all scalar integrability explicit. -/
theorem integral_weighted_det_mul_star (μ : Measure E) [SigmaFinite μ]
    (w : E → ℂ) (f : n → E → ℂ)
    (hI : ∀ i j, Integrable (fun x => w x * (f i x * star (f j x))) μ) :
    (∫ z : n → E, (∏ i, w (z i)) *
      ((basisEvaluationMatrix f z).det * star (basisEvaluationMatrix f z).det)
      ∂Measure.pi (fun _ : n => μ)) =
      (Fintype.card n).factorial *
        (Matrix.of fun i j => ∫ x, w x * (f i x * star (f j x)) ∂μ).det := by
  have htermI (s t : Equiv.Perm n) :
      Integrable (fun z : n → E => ∏ i, (w (z i) * (f (s i) (z i) * star (f (t i) (z i)))))
        (Measure.pi fun _ : n => μ) := Integrable.fintype_prod_dep (fun i => hI (s i) (t i))
  have hterm (s t : Equiv.Perm n) :
      (∫ z : n → E, ∏ i, (w (z i) * (f (s i) (z i) * star (f (t i) (z i))))
        ∂Measure.pi (fun _ : n => μ)) =
      ∏ i, (∫ x, w x * (f (s i) x * star (f (t i) x)) ∂μ) :=
    integral_fintype_prod_eq_prod (fun i x => w x * (f (s i) x * star (f (t i) x)))
  simp_rw [weighted_determinant_expansion]
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum Finset.univ (fun t ht => (htermI _ t).const_mul _),
      integral_const_mul, hterm]
    exact double_permutation_gram (Matrix.of fun i j => ∫ x, w x * (f i x * star (f j x)) ∂μ)
  · intro s hs
    apply integrable_finsetSum
    intro t ht
    exact (htermI s t).const_mul _

/-- Weighted Hermite Gram matrix for the fixed scalar reference and base size N. -/
def ellipticWeightedHermiteGram (N : Size) (c : ℂ) (w : ℂ → ℝ) : Mat N :=
  Matrix.of fun i j => ∫ u, (w u : ℂ) *
    ((heatHermite N c i).eval u * star ((heatHermite N c j).eval u)) ∂ellipticParticleReference N c

private theorem integrable_bounded_weight_heatHermite (N : Size) (c : ℂ) (w : ℂ → ℝ)
    (hw : Measurable w) (M : ℝ) (hM : ∀ u, ‖w u‖ ≤ M) (i j : ℕ) :
    Integrable (fun u => (w u : ℂ) *
      ((heatHermite N c i).eval u * star ((heatHermite N c j).eval u)))
      (ellipticParticleReference N c) := by
  apply (integrable_ellipticScalarGaussian_polynomial_mul_star _ _ _ _).bdd_mul
  · exact (Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun u => by simpa only [Complex.norm_real] using hM u)

/-- Exact bounded-weight normalization of the actual ensemble as a finite Gram determinant. -/
theorem integral_ellipticEnsemble_product_weight (N : Size) (c : ℂ) (w : ℂ → ℝ)
    (hw : Measurable w) (M : ℝ) (hM : ∀ u, ‖w u‖ ≤ M) :
    ((∫ x : Fin (N : ℕ) → ℂ, ∏ i, w (x i) ∂ellipticPolynomialEnsemble N c : ℝ) : ℂ) =
      (ellipticWeightedHermiteGram N c w).det /
        ∏ k : Fin (N : ℕ), (ellipticHermiteNormSq N k : ℂ) := by
  have ha := integral_weighted_det_mul_star (ellipticParticleReference N c)
    (fun u => (w u : ℂ)) (fun k : Fin (N : ℕ) => (heatHermite N c k).eval)
    (fun i j => integrable_bounded_weight_heatHermite N c w hw M hM i j)
  simp_rw [det_heatHermite_evaluation_eq_vandermonde] at ha
  have he (x : Fin (N : ℕ) → ℂ) :
      (∏ i, (w (x i) : ℂ)) * ((Matrix.vandermonde x).det * star (Matrix.vandermonde x).det) =
        (((∏ i, w (x i)) * ‖(Matrix.vandermonde x).det‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj', Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_prod]
  simp_rw [he] at ha
  rw [integral_complex_ofReal] at ha
  have hreal : (∫ x : Fin (N : ℕ) → ℂ, ∏ i, w (x i) ∂ellipticPolynomialEnsemble N c) =
      (∫ x : Fin (N : ℕ) → ℂ, (∏ i, w (x i)) * ‖(Matrix.vandermonde x).det‖ ^ 2
        ∂ellipticParticleProduct N c) / ellipticEnsembleNormalization N := by
    unfold ellipticPolynomialEnsemble
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun x => ENNReal.ofReal (ellipticEnsembleDensity N x))
      (ENNReal.measurable_ofReal.comp (continuous_ellipticEnsembleDensity N).measurable)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (ellipticEnsembleDensity_nonneg N _), smul_eq_mul]
    have ht (x : Fin (N : ℕ) → ℂ) : ellipticEnsembleDensity N x * (∏ i, w (x i)) =
        ((∏ i, w (x i)) * ‖(Matrix.vandermonde x).det‖ ^ 2) / ellipticEnsembleNormalization N := by
      unfold ellipticEnsembleDensity
      ring
    simp_rw [ht]
    exact integral_div _ _
  rw [hreal, Complex.ofReal_div]
  change (Complex.ofReal (∫ x : Fin (N : ℕ) → ℂ,
    (∏ i, w (x i)) * ‖(Matrix.vandermonde x).det‖ ^ 2
      ∂Measure.pi (fun _ : Fin (N : ℕ) => ellipticParticleReference N c))) / _ = _
  rw [ha]
  simp only [Fintype.card_fin]
  change (((N : ℕ).factorial : ℂ) * (ellipticWeightedHermiteGram N c w).det) / _ = _
  have hnorm : (ellipticEnsembleNormalization N : ℂ) =
      ((N : ℕ).factorial : ℂ) * ∏ k : Fin (N : ℕ), (ellipticHermiteNormSq N k : ℂ) := by
    simp only [ellipticEnsembleNormalization, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_prod]
  rw [hnorm]
  have hf : (((N : ℕ).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp : (∏ k : Fin (N : ℕ), (ellipticHermiteNormSq N k : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => by exact_mod_cast (ellipticHermiteNormSq_pos N k).ne')
  field_simp

/-- Exact Laplace transform of any bounded measurable real linear statistic. -/
theorem integral_ellipticEnsemble_exp_sum (N : Size) (c : ℂ) (f : ℂ → ℝ)
    (hf : Measurable f) (M : ℝ) (hM : ∀ u, ‖f u‖ ≤ M) (t : ℝ) :
    ((∫ x : Fin (N : ℕ) → ℂ, Real.exp (t * ∑ i, f (x i))
      ∂ellipticPolynomialEnsemble N c : ℝ) : ℂ) =
      (ellipticWeightedHermiteGram N c (fun u => Real.exp (t * f u))).det /
        ∏ k : Fin (N : ℕ), (ellipticHermiteNormSq N k : ℂ) := by
  have hweight : Measurable (fun u => Real.exp (t * f u)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hf)
  have hb (u : ℂ) : ‖Real.exp (t * f u)‖ ≤ Real.exp (|t| * M) := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      t * f u ≤ |t * f u| := le_abs_self _
      _ = |t| * |f u| := abs_mul _ _
      _ ≤ |t| * M := mul_le_mul_of_nonneg_left (hM u) (abs_nonneg t)
  have he (x : Fin (N : ℕ) → ℂ) : Real.exp (t * ∑ i, f (x i)) =
      ∏ i, Real.exp (t * f (x i)) := by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [he]
  exact integral_ellipticEnsemble_product_weight N c _ hweight _ hb

/-- Bounded coordinate weights give a genuinely integrable product under the actual probability law. -/
theorem integrable_ellipticEnsemble_product_weight (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (w : ℂ → ℝ) (hw : Measurable w) (M : ℝ) (hM : ∀ u, ‖w u‖ ≤ M) :
    Integrable (fun x : Fin (N : ℕ) → ℂ => ∏ i, w (x i)) (ellipticPolynomialEnsemble N c) := by
  let := ellipticPolynomialEnsemble_isProbabilityMeasure N c hc
  have hm : Measurable (fun x : Fin (N : ℕ) → ℂ => ∏ i, w (x i)) :=
    Finset.measurable_prod Finset.univ (fun i _ => hw.comp (measurable_pi_apply i))
  have hb (x : Fin (N : ℕ) → ℂ) : ‖∏ i, w (x i)‖ ≤ M ^ (N : ℕ) := by
    rw [norm_prod]
    calc
      ∏ i, ‖w (x i)‖ ≤ ∏ _ : Fin (N : ℕ), M := Finset.prod_le_prod₀
        (fun _ _ => norm_nonneg _) (fun i _ => hM (x i))
      _ = _ := by simp
  exact (memLp_top_of_bound hm.aestronglyMeasurable (M ^ (N : ℕ))
    (Filter.Eventually.of_forall hb)).integrable (by simp)

/-- Bounded real linear statistics have a genuinely integrable exponential. -/
theorem integrable_ellipticEnsemble_exp_sum (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (f : ℂ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ u, ‖f u‖ ≤ M) (t : ℝ) :
    Integrable (fun x : Fin (N : ℕ) → ℂ => Real.exp (t * ∑ i, f (x i)))
      (ellipticPolynomialEnsemble N c) := by
  have hweight : Measurable (fun u => Real.exp (t * f u)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hf)
  have hb (u : ℂ) : ‖Real.exp (t * f u)‖ ≤ Real.exp (|t| * M) := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      t * f u ≤ |t * f u| := le_abs_self _
      _ = |t| * |f u| := abs_mul _ _
      _ ≤ |t| * M := mul_le_mul_of_nonneg_left (hM u) (abs_nonneg t)
  have h := integrable_ellipticEnsemble_product_weight N c hc _ hweight _ hb
  simpa only [Finset.mul_sum, Real.exp_sum] using h

end HeatFlow
