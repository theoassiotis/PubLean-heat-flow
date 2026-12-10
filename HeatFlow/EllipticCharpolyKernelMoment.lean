module

public import HeatFlow.EllipticEnsembleCorrelations

@[expose] public section
noncomputable section
open MeasureTheory Finset Polynomial
open scoped ENNReal NNReal Matrix
namespace HeatFlow

/-- Projection rank is independent of the fixed heat/Gaussian size N. -/
def ellipticHermiteKernelRank (N : Size) (c : ℂ) (rank : ℕ) (z w : ℂ) : ℂ :=
  orthogonalProjectionKernel (fun k : Fin rank => (heatHermite N c k).eval)
    (fun k : Fin rank => (ellipticHermiteNormSq N k : ℂ)) z w

private theorem rank_weight_ne_zero (N : Size) (k : ℕ) : (ellipticHermiteNormSq N k : ℂ) ≠ 0 := by
  exact_mod_cast (ellipticHermiteNormSq_pos N k).ne'

private theorem rank_orthog (N : Size) (c : ℂ) (hc : ‖c‖ < 1) (rank : ℕ) (k l : Fin rank) :
    (∫ u, (heatHermite N c k).eval u * star ((heatHermite N c l).eval u)
      ∂ellipticParticleReference N c) = if k = l then (ellipticHermiteNormSq N k : ℂ) else 0 := by
  simpa only [Fin.val_inj] using integral_ellipticParticleReference_heatHermite N c hc k l

private theorem rank_integrable_diag (N : Size) (c : ℂ) (rank : ℕ) :
    Integrable (fun u => ellipticHermiteKernelRank N c rank u u) (ellipticParticleReference N c) := by
  unfold ellipticHermiteKernelRank orthogonalProjectionKernel
  apply integrable_finsetSum
  intro k hk
  exact (integrable_ellipticScalarGaussian_polynomial_mul_star _ _ _ _).div_const _

private theorem rank_integrable_mul (N : Size) (c : ℂ) (rank : ℕ) (z w : ℂ) :
    Integrable (fun u => ellipticHermiteKernelRank N c rank z u * ellipticHermiteKernelRank N c rank u w)
      (ellipticParticleReference N c) :=
  integrable_orthogonalProjectionKernel_mul _ _ _
    (fun _ _ => integrable_ellipticScalarGaussian_polynomial_mul_star _ _ _ _) z w

private theorem rank_trace (N : Size) (c : ℂ) (hc : ‖c‖ < 1) (rank : ℕ) :
    (∫ u, ellipticHermiteKernelRank N c rank u u ∂ellipticParticleReference N c) = (rank : ℂ) := by
  exact (integral_orthogonalProjectionKernel_diagonal (ellipticParticleReference N c)
    (fun k : Fin rank => (heatHermite N c k).eval)
    (fun k : Fin rank => (ellipticHermiteNormSq N k : ℂ)) (fun k => rank_weight_ne_zero N k)
    (fun _ _ => integrable_ellipticScalarGaussian_polynomial_mul_star _ _ _ _)
    (rank_orthog N c hc rank)).trans (by simp)

private theorem rank_reproduces (N : Size) (c : ℂ) (hc : ‖c‖ < 1) (rank : ℕ) (z w : ℂ) :
    (∫ u, ellipticHermiteKernelRank N c rank z u * ellipticHermiteKernelRank N c rank u w
      ∂ellipticParticleReference N c) = ellipticHermiteKernelRank N c rank z w :=
  integral_orthogonalProjectionKernel_mul (ellipticParticleReference N c)
    (fun k : Fin rank => (heatHermite N c k).eval)
    (fun k : Fin rank => (ellipticHermiteNormSq N k : ℂ)) (fun k => rank_weight_ne_zero N k)
    (fun _ _ => integrable_ellipticScalarGaussian_polynomial_mul_star _ _ _ _)
    (rank_orthog N c hc rank) z w

private theorem rank_allFiniteLp_det {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (N : Size) (c : ℂ) (rank : ℕ) {m : ℕ} (x : Ω → Fin m → ℂ)
    (hx : ∀ i, AllFiniteLp P (fun ω => x ω i)) :
    AllFiniteLp P (fun ω => kernelConfigurationDeterminant (ellipticHermiteKernelRank N c rank) (x ω)) := by
  apply allFiniteLp_det
  intro i j
  simp only [Matrix.of_apply, ellipticHermiteKernelRank, orthogonalProjectionKernel]
  apply AllFiniteLp.finset_sum
  intro k hk
  have h := (allFiniteLp_polynomial_eval (fun ω => x ω i) (hx i) (heatHermite N c k)).mul
    (allFiniteLp_polynomial_eval (fun ω => x ω j) (hx j) (heatHermite N c k)).star
  simpa only [div_eq_mul_inv, mul_comm] using h.const_mul ((ellipticHermiteNormSq N k : ℂ)⁻¹)

private theorem rank_integrable_append (N : Size) (c : ℂ) (rank : ℕ) {k m : ℕ} (x : Fin m → ℂ) :
    Integrable (fun y : Fin k → ℂ =>
      kernelConfigurationDeterminant (ellipticHermiteKernelRank N c rank) (Fin.append y x))
      (Measure.pi fun _ : Fin k => ellipticParticleReference N c) := by
  apply (rank_allFiniteLp_det N c rank (fun y => Fin.append y x) ?_ 1 (by norm_num)).integrable le_rfl
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact allFiniteLp_ellipticProductGaussian_coordinate
      (fun _ : Fin k => (1 / (N : ℝ))) (fun _ : Fin k => c / (N : ℂ)) j
  · simpa only [Fin.append_right] using
      AllFiniteLp.const (Measure.pi fun _ : Fin k => ellipticParticleReference N c) (x j)

/-- Product marginal formula at arbitrary projection rank while the base size stays fixed. -/
theorem integral_ellipticHermiteKernelRank_append (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (rank : ℕ) {k m : ℕ} (x : Fin m → ℂ) :
    (∫ y : Fin k → ℂ,
      kernelConfigurationDeterminant (ellipticHermiteKernelRank N c rank) (Fin.append y x)
      ∂(Measure.pi fun _ : Fin k => ellipticParticleReference N c)) =
      (∏ j ∈ Finset.range k, ((rank : ℂ) - ((m + j : ℕ) : ℂ))) *
        kernelConfigurationDeterminant (ellipticHermiteKernelRank N c rank) x := by
  induction k with
  | zero =>
      have he (y : Fin 0 → ℂ) : Fin.append y x = x ∘ Fin.cast (Nat.zero_add m) :=
        Fin.append_left_nil y x rfl
      simp_rw [he]
      have hd : kernelConfigurationDeterminant (ellipticHermiteKernelRank N c rank)
          (x ∘ Fin.cast (Nat.zero_add m)) =
          kernelConfigurationDeterminant (ellipticHermiteKernelRank N c rank) x :=
        kernelConfigurationDeterminant_comp_equiv _ x (finCongr (Nat.zero_add m))
      simp [hd]
  | succ k hk =>
      rw [integral_pi_cons _ _ (rank_integrable_append N c rank x)]
      have he (y : Fin k → ℂ) (u : ℂ) :
          kernelConfigurationDeterminant (ellipticHermiteKernelRank N c rank)
            (Fin.append (Fin.cons u y) x) =
          kernelConfigurationDeterminant (ellipticHermiteKernelRank N c rank)
            (Fin.cons u (Fin.append y x)) := by
        rw [Fin.append_cons]
        exact kernelConfigurationDeterminant_comp_equiv _ _ (finCongr (Nat.add_right_comm k 1 m))
      simp_rw [he, integral_kernelConfigurationDeterminant_cons (ellipticParticleReference N c)
        (ellipticHermiteKernelRank N c rank) (rank : ℂ) (rank_integrable_diag N c rank)
        (rank_trace N c hc rank) (rank_integrable_mul N c rank) (rank_reproduces N c hc rank)]
      rw [integral_const_mul, hk, Finset.prod_range_succ]
      push_cast
      ring

/-- Appending a point factors the Vandermonde by the monic characteristic product. -/
theorem det_vandermonde_snoc {n : ℕ} (y : Fin n → ℂ) (z : ℂ) :
    (Matrix.vandermonde (Fin.snoc y z)).det =
      (Matrix.vandermonde y).det * ∏ i, (z - y i) := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_castSucc]
  have hinner (i : Fin n) :
      (∏ j ∈ Finset.Ioi i.castSucc, ((Fin.snoc y z : Fin (n + 1) → ℂ) j - (Fin.snoc y z : Fin (n + 1) → ℂ) i.castSucc)) =
        (∏ j ∈ Finset.Ioi i, (y j - y i)) * (z - y i) := by
    rw [← Finset.filter_lt_eq_Ioi, Finset.prod_filter, Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_lt_last, ite_true, Fin.snoc_last, Fin.snoc_castSucc,
      Fin.castSucc_lt_castSucc_iff]
    rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]
  simp_rw [hinner]
  have hlast : Finset.Ioi (Fin.last n) = ∅ := by
    ext j
    simp [not_lt_of_ge (Fin.le_last j)]
  simp only [hlast, Finset.prod_empty, mul_one, Finset.prod_mul_distrib]

/-- Full-rank Gram determinant with the fixed-size heat-Hermite family. -/
theorem det_ellipticHermiteKernelRank (N : Size) (c : ℂ) (rank : ℕ) (x : Fin rank → ℂ) :
    kernelConfigurationDeterminant (ellipticHermiteKernelRank N c rank) x =
      ((‖(Matrix.vandermonde x).det‖ ^ 2 : ℝ) : ℂ) /
        ∏ k : Fin rank, (ellipticHermiteNormSq N k : ℂ) := by
  change (Matrix.of fun i j : Fin rank => orthogonalProjectionKernel
    (fun k : Fin rank => (heatHermite N c k).eval)
    (fun k : Fin rank => (ellipticHermiteNormSq N k : ℂ)) (x i) (x j)).det = _
  rw [det_orthogonalProjectionKernel_matrix]
  have hd : (basisEvaluationMatrix (fun k : Fin rank => (heatHermite N c k).eval) x).det =
      (Matrix.vandermonde x).det :=
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
      (fun k : Fin rank => heatHermite N c k)
      (fun k => heatHermite_natDegree N c k) (fun k => heatHermite_monic N c k)).symm
  simp [hd, Complex.mul_conj']

private theorem rank_succ_singleton_integral (N : Size) (c : ℂ) (hc : ‖c‖ < 1) (z : ℂ) :
    (∫ y : Fin (N : ℕ) → ℂ,
      kernelConfigurationDeterminant (ellipticHermiteKernelRank N c ((N : ℕ) + 1)) (Fin.snoc y z)
      ∂ellipticParticleProduct N c) =
      ((N : ℕ).factorial : ℂ) * ellipticHermiteKernelRank N c ((N : ℕ) + 1) z z := by
  have h := integral_ellipticHermiteKernelRank_append N c hc ((N : ℕ) + 1)
    (k := (N : ℕ)) (fun _ : Fin 1 => z)
  simp only [Fin.append_right_eq_snoc] at h
  have hp : (∏ j ∈ Finset.range (N : ℕ),
      ((((N : ℕ) + 1 : ℕ) : ℂ) - ((1 + j : ℕ) : ℂ))) = ((N : ℕ).factorial : ℂ) := by
    rw [← Nat.descFactorial_self (N : ℕ), Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Nat.cast_sub (Nat.le_of_lt (Finset.mem_range.mp hj))]
    push_cast
    ring
  rw [hp] at h
  simpa only [ellipticParticleProduct, kernelConfigurationDeterminant, Matrix.det_fin_one,
    Matrix.of_apply] using h

/-- Exact augmented Vandermonde Gaussian integral, before ensemble normalization. -/
theorem integral_augmented_vandermonde_norm_sq (N : Size) (c : ℂ) (hc : ‖c‖ < 1) (z : ℂ) :
    ((∫ y : Fin (N : ℕ) → ℂ, ‖(Matrix.vandermonde (Fin.snoc y z)).det‖ ^ 2
      ∂ellipticParticleProduct N c : ℝ) : ℂ) =
      ((N : ℕ).factorial : ℂ) *
        (∏ k : Fin ((N : ℕ) + 1), (ellipticHermiteNormSq N k : ℂ)) *
          ellipticHermiteKernelRank N c ((N : ℕ) + 1) z z := by
  have hp : (∏ k : Fin ((N : ℕ) + 1), (ellipticHermiteNormSq N k : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => rank_weight_ne_zero N k)
  have he (y : Fin (N : ℕ) → ℂ) :
      ((‖(Matrix.vandermonde (Fin.snoc y z)).det‖ ^ 2 : ℝ) : ℂ) =
      (∏ k : Fin ((N : ℕ) + 1), (ellipticHermiteNormSq N k : ℂ)) *
        kernelConfigurationDeterminant (ellipticHermiteKernelRank N c ((N : ℕ) + 1)) (Fin.snoc y z) := by
    rw [det_ellipticHermiteKernelRank]
    field_simp
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_const_mul, rank_succ_singleton_integral N c hc]
  ring

/-- Dividing the augmented Vandermonde identity by the checked ensemble normalization. -/
theorem integral_ellipticEnsemble_charpoly_norm_sq_eq_kernel (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) (z : ℂ) :
    ((∫ y : Fin (N : ℕ) → ℂ, ‖∏ i, (z - y i)‖ ^ 2
      ∂ellipticPolynomialEnsemble N c : ℝ) : ℂ) =
      (ellipticHermiteNormSq N (N : ℕ) : ℂ) *
        ellipticHermiteKernelRank N c ((N : ℕ) + 1) z z := by
  have hreal : (∫ y : Fin (N : ℕ) → ℂ, ‖∏ i, (z - y i)‖ ^ 2
      ∂ellipticPolynomialEnsemble N c) =
      (∫ y : Fin (N : ℕ) → ℂ, ‖(Matrix.vandermonde (Fin.snoc y z)).det‖ ^ 2
        ∂ellipticParticleProduct N c) / ellipticEnsembleNormalization N := by
    unfold ellipticPolynomialEnsemble
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun y => ENNReal.ofReal (ellipticEnsembleDensity N y))
      (ENNReal.measurable_ofReal.comp (continuous_ellipticEnsembleDensity N).measurable)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (ellipticEnsembleDensity_nonneg N _), smul_eq_mul]
    have he (y : Fin (N : ℕ) → ℂ) : ellipticEnsembleDensity N y * ‖∏ i, (z - y i)‖ ^ 2 =
        ‖(Matrix.vandermonde (Fin.snoc y z)).det‖ ^ 2 / ellipticEnsembleNormalization N := by
      simp only [ellipticEnsembleDensity, det_vandermonde_snoc, norm_mul, mul_pow]
      ring
    simp_rw [he]
    exact integral_div _ _
  rw [hreal, Complex.ofReal_div, integral_augmented_vandermonde_norm_sq N c hc]
  have hnorm : (ellipticEnsembleNormalization N : ℂ) =
      ((N : ℕ).factorial : ℂ) * ∏ k : Fin (N : ℕ), (ellipticHermiteNormSq N k : ℂ) := by
    simp only [ellipticEnsembleNormalization, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_prod]
  rw [hnorm, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hf : (((N : ℕ).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp : (∏ k : Fin (N : ℕ), (ellipticHermiteNormSq N k : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => rank_weight_ne_zero N k)
  field_simp

/-- Equation (35): the exact characteristic-polynomial second moment, with base size N and rank N+1. -/
theorem integral_ellipticEnsemble_charpoly_norm_sq (N : Size) (c : ℂ) (hc : ‖c‖ < 1) (z : ℂ) :
    (∫ y : Fin (N : ℕ) → ℂ, ‖∏ i, (z - y i)‖ ^ 2 ∂ellipticPolynomialEnsemble N c) =
      ellipticHermiteNormSq N (N : ℕ) * ∑ k : Fin ((N : ℕ) + 1),
        ‖(heatHermite N c k).eval z‖ ^ 2 / ellipticHermiteNormSq N k := by
  have h := integral_ellipticEnsemble_charpoly_norm_sq_eq_kernel N c hc z
  have hkernel : ellipticHermiteKernelRank N c ((N : ℕ) + 1) z z =
      ((∑ k : Fin ((N : ℕ) + 1), ‖(heatHermite N c k).eval z‖ ^ 2 /
        ellipticHermiteNormSq N k : ℝ) : ℂ) := by
    simp [ellipticHermiteKernelRank, orthogonalProjectionKernel, Complex.mul_conj']
  rw [hkernel, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- The augmented Vandermonde moment is genuinely integrable under the actual Gaussian product. -/
theorem integrable_augmented_vandermonde_norm_sq (N : Size) (c z : ℂ) :
    Integrable (fun y : Fin (N : ℕ) → ℂ => ‖(Matrix.vandermonde (Fin.snoc y z)).det‖ ^ 2)
      (ellipticParticleProduct N c) := by
  have hI := rank_integrable_append N c ((N : ℕ) + 1) (k := (N : ℕ)) (fun _ : Fin 1 => z)
  simp only [Fin.append_right_eq_snoc] at hI
  have hp : (∏ k : Fin ((N : ℕ) + 1), (ellipticHermiteNormSq N k : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => rank_weight_ne_zero N k)
  have he (y : Fin (N : ℕ) → ℂ) :
      ((‖(Matrix.vandermonde (Fin.snoc y z)).det‖ ^ 2 : ℝ) : ℂ) =
      (∏ k : Fin ((N : ℕ) + 1), (ellipticHermiteNormSq N k : ℂ)) *
        kernelConfigurationDeterminant (ellipticHermiteKernelRank N c ((N : ℕ) + 1)) (Fin.snoc y z) := by
    rw [det_ellipticHermiteKernelRank]
    field_simp
  have hC : Integrable (fun y : Fin (N : ℕ) → ℂ =>
      ((‖(Matrix.vandermonde (Fin.snoc y z)).det‖ ^ 2 : ℝ) : ℂ)) (ellipticParticleProduct N c) := by
    simp_rw [he]
    exact hI.const_mul _
  have hR := hC.re
  change Integrable (fun y : Fin (N : ℕ) → ℂ =>
    Complex.re (Complex.ofReal (‖(Matrix.vandermonde (Fin.snoc y z)).det‖ ^ 2))) _ at hR
  simpa only [Complex.ofReal_re] using hR

/-- The characteristic-polynomial square is genuinely integrable under the actual ensemble. -/
theorem integrable_ellipticEnsemble_charpoly_norm_sq (N : Size) (c z : ℂ) :
    Integrable (fun y : Fin (N : ℕ) → ℂ => ‖∏ i, (z - y i)‖ ^ 2)
      (ellipticPolynomialEnsemble N c) := by
  unfold ellipticPolynomialEnsemble
  apply (integrable_withDensity_iff_integrable_smul'
    (f := fun y => ENNReal.ofReal (ellipticEnsembleDensity N y))
    (ENNReal.measurable_ofReal.comp (continuous_ellipticEnsembleDensity N).measurable)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).2
  simp only [ENNReal.toReal_ofReal (ellipticEnsembleDensity_nonneg N _), smul_eq_mul]
  have he (y : Fin (N : ℕ) → ℂ) : ellipticEnsembleDensity N y * ‖∏ i, (z - y i)‖ ^ 2 =
      ‖(Matrix.vandermonde (Fin.snoc y z)).det‖ ^ 2 / ellipticEnsembleNormalization N := by
    simp only [ellipticEnsembleDensity, det_vandermonde_snoc, norm_mul, mul_pow]
    ring
  simp_rw [he]
  exact (integrable_augmented_vandermonde_norm_sq N c z).div_const _

end HeatFlow
