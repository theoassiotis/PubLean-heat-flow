module

public import HeatFlow.EllipticEnsembleCorrelations
public import HeatFlow.EllipticMeanDensityBounds
public import HeatFlow.EllipticActualEigenvalueLaw
public import HeatFlow.ZeroMeasure
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal BigOperators

namespace HeatFlow

private theorem size_pred_add_one (N : Size) : (N : ℕ) - 1 + 1 = (N : ℕ) :=
  Nat.sub_add_cancel N.pos

/-- The last coordinate of the normalized finite ensemble, hence a uniformly sampled particle. -/
def ellipticMeanSpectrumMeasure (N : Size) (c : ℂ) : Measure ℂ :=
  (ellipticPolynomialEnsemble N c).map
    (fun x => x (Fin.cast (Nat.sub_add_cancel N.pos) (Fin.last ((N : ℕ) - 1))))

/-- The mean spectrum is a probability measure for each strict ellipticity parameter. -/
theorem isProbabilityMeasure_ellipticMeanSpectrumMeasure (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) : IsProbabilityMeasure (ellipticMeanSpectrumMeasure N c) := by
  let := ellipticPolynomialEnsemble_isProbabilityMeasure N c hc
  unfold ellipticMeanSpectrumMeasure
  infer_instance

private theorem map_fst_withDensity_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    ((μ.prod ν).withDensity f).map Prod.fst =
      μ.withDensity (fun x => ∫⁻ y, f (x, y) ∂ν) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have hp : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) := by
    ext x
    simp
  rw [hp, setLIntegral_prod _ hf.aemeasurable, Measure.restrict_univ]

private theorem integral_marginal_one (N : Size) (c z : ℂ) (hc : ‖c‖ < 1) :
    (∫ y : Fin ((N : ℕ) - 1) → ℂ,
      ellipticEnsembleDensity N
        (Fin.snoc y z ∘ Fin.cast (size_pred_add_one N).symm)
      ∂(Measure.pi fun _ : Fin ((N : ℕ) - 1) => ellipticParticleReference N c)) =
      (ellipticProjectionKernel N c z z).re / (N : ℝ) := by
  have h := congrArg Complex.re
    (ellipticEnsembleMarginalDensity_eq_det_kernel N c hc N.pos (fun _ : Fin 1 => z))
  have hdet : kernelConfigurationDeterminant (ellipticProjectionKernel N c)
      (fun _ : Fin 1 => z) = ellipticProjectionKernel N c z z := by
    simp only [kernelConfigurationDeterminant, Matrix.det_fin_one, Matrix.of_apply]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  have hfact : (((N : ℕ) - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hratio : (((N : ℕ) - 1).factorial : ℝ) / ((N : ℕ).factorial : ℝ) = (N : ℝ)⁻¹ := by
    nth_rw 2 [← size_pred_add_one N]
    rw [Nat.factorial_succ, Nat.cast_mul, size_pred_add_one N]
    field_simp
  simp only [Complex.ofReal_re, hdet, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.re_ofReal_mul, hratio, inv_mul_eq_div, ellipticEnsembleMarginalDensity,
    Fin.append_right_eq_snoc] at h
  exact h

private theorem lintegral_marginal_one (N : Size) (c z : ℂ) (hc : ‖c‖ < 1) :
    (∫⁻ y : Fin ((N : ℕ) - 1) → ℂ,
      ENNReal.ofReal (ellipticEnsembleDensity N
        (Fin.snoc y z ∘ Fin.cast (size_pred_add_one N).symm))
      ∂(Measure.pi fun _ : Fin ((N : ℕ) - 1) => ellipticParticleReference N c)) =
      ENNReal.ofReal ((ellipticProjectionKernel N c z z).re / (N : ℝ)) := by
  have hI := (integrable_ellipticProjectionKernelDeterminant_append N c
    (k := (N : ℕ) - 1) (fun _ : Fin 1 => z)).div_const (((N : ℕ).factorial : ℂ))
  have hI' := hI.re
  change Integrable (fun y =>
    (kernelConfigurationDeterminant (ellipticProjectionKernel N c)
      (Fin.append y (fun _ : Fin 1 => z)) / (((N : ℕ).factorial : ℂ))).re) _ at hI'
  simp_rw [← ellipticEnsembleDensity_append_eq_kernel N c N.pos (fun _ : Fin 1 => z),
    Complex.ofReal_re, Fin.append_right_eq_snoc] at hI'
  rw [← ofReal_integral_eq_lintegral_ofReal hI'
    (Filter.Eventually.of_forall (fun _ => ellipticEnsembleDensity_nonneg N _)),
    integral_marginal_one N c z hc]

/-- The one-particle marginal relative to the scalar Gaussian reference measure. -/
theorem ellipticMeanSpectrumMeasure_eq_scalar_withDensity (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) :
    ellipticMeanSpectrumMeasure N c = (ellipticParticleReference N c).withDensity
      (fun z => ENNReal.ofReal ((ellipticProjectionKernel N c z z).re / (N : ℝ))) := by
  let k := (N : ℕ) - 1
  let μ := ellipticParticleReference N c
  let ν := Measure.pi (fun _ : Fin k => μ)
  let e₀ := MeasurableEquiv.piCongrLeft (fun _ : Fin (N : ℕ) => ℂ) (finCongr (size_pred_add_one N))
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) (Fin.last k)
  let e := e₀.symm.trans e₁
  have he : MeasurePreserving e (ellipticParticleProduct N c) (μ.prod ν) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (Fin.last k)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin (N : ℕ) => μ) (finCongr (size_pred_add_one N))).symm
  have hproj (x : Fin (N : ℕ) → ℂ) :
      (e x).1 = x (Fin.cast (size_pred_add_one N) (Fin.last k)) := rfl
  have hinv (p : ℂ × (Fin k → ℂ)) :
      e.symm p = Fin.snoc p.2 p.1 ∘ Fin.cast (size_pred_add_one N).symm := by
    change e₀ (e₁.symm p) = _
    have h₁ : e₁.symm p = Fin.snoc p.2 p.1 := by
      simp [e₁, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']
    rw [h₁]
    funext i
    obtain ⟨j, rfl⟩ := (finCongr (size_pred_add_one N)).surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp
  have hm : Measurable (fun x => ENNReal.ofReal (ellipticEnsembleDensity N x)) :=
    (continuous_ellipticEnsembleDensity N).measurable.ennreal_ofReal
  rw [ellipticMeanSpectrumMeasure, ellipticPolynomialEnsemble, ← funext hproj]
  change Measure.map (Prod.fst ∘ e) _ = _
  rw [← Measure.map_map measurable_fst e.measurable, OV.MatrixModel.map_withDensity_equiv _ e hm,
    he.map_eq]
  have hm' : Measurable (fun p => ENNReal.ofReal (ellipticEnsembleDensity N (e.symm p))) :=
    hm.comp e.symm.measurable
  rw [map_fst_withDensity_prod μ ν hm']
  congr 1
  funext z
  simp_rw [hinv]
  exact lintegral_marginal_one N c z hc

/-- The diagonal projection kernel in squared-polynomial form. -/
theorem ellipticProjectionKernel_diagonal_re (N : Size) (c z : ℂ) :
    (ellipticProjectionKernel N c z z).re =
      ∑ n ∈ Finset.range (N : ℕ), ‖(heatHermite N c n).eval z‖ ^ 2 / ellipticHermiteNormSq N n := by
  rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    ‖(heatHermite N c n).eval z‖ ^ 2 / ellipticHermiteNormSq N n) (N : ℕ)]
  unfold ellipticProjectionKernel orthogonalProjectionKernel
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.star_def, Complex.mul_conj', Complex.div_ofReal_re, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The planar Lebesgue density of the normalized one-particle marginal. -/
theorem ellipticMeanSpectrumDensity_eq_scalar_mul_diagonal (N : Size) (c z : ℂ) :
    ellipticMeanSpectrumDensity N c z =
      ellipticParticleLebesgueDensity N c z *
        ((ellipticProjectionKernel N c z z).re / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  rw [ellipticProjectionKernel_diagonal_re]
  unfold ellipticMeanSpectrumDensity ellipticParticleLebesgueDensity ellipticScalarQuadratic
  simp only [sub_zero, one_mul, one_pow, mul_div_assoc]
  field_simp

/-- The actual one-coordinate law equals the checked planar kernel density. -/
theorem ellipticMeanSpectrumMeasure_eq_withDensity (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) : ellipticMeanSpectrumMeasure N c =
      volume.withDensity (fun z => ENNReal.ofReal (ellipticMeanSpectrumDensity N c z)) := by
  have hdiag : Continuous (fun z => (ellipticProjectionKernel N c z z).re / (N : ℝ)) := by
    simp_rw [ellipticProjectionKernel_diagonal_re]
    fun_prop
  rw [ellipticMeanSpectrumMeasure_eq_scalar_withDensity N c hc,
    ellipticParticleReference_eq_withDensity N c hc,
    ← withDensity_mul _ (continuous_ellipticParticleLebesgueDensity N c).measurable.ennreal_ofReal
      hdiag.measurable.ennreal_ofReal]
  congr 1
  funext z
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (ellipticParticleLebesgueDensity_nonneg N c z),
    ← ellipticMeanSpectrumDensity_eq_scalar_mul_diagonal]

/-- Scalar Gaussian integration against the diagonal kernel computes every one-particle test. -/
theorem integral_ellipticMeanSpectrumMeasure_eq_integral_diagonal (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) (f : ℂ → ℝ) :
    (∫ z, f z ∂ellipticMeanSpectrumMeasure N c) =
      (N : ℝ)⁻¹ * ∫ z, f z * (ellipticProjectionKernel N c z z).re
        ∂ellipticParticleReference N c := by
  have hd : Continuous (fun z => (ellipticProjectionKernel N c z z).re / (N : ℝ)) := by
    simp_rw [ellipticProjectionKernel_diagonal_re]
    fun_prop
  have hn (z : ℂ) : 0 ≤ (ellipticProjectionKernel N c z z).re / (N : ℝ) := by
    rw [ellipticProjectionKernel_diagonal_re]
    exact div_nonneg (Finset.sum_nonneg fun n _ =>
      div_nonneg (sq_nonneg _) (ellipticHermiteNormSq_pos N n).le) (by positivity)
  rw [ellipticMeanSpectrumMeasure_eq_scalar_withDensity N c hc,
    integral_withDensity_eq_integral_toReal_smul hd.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (hn z), smul_eq_mul]
  ring

/-- The same mean test as a finite sum of heat-Hermite scalar integrals. -/
theorem integral_ellipticMeanSpectrumMeasure_eq_sum_heatHermite (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) (f : ℂ → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) :
    (∫ z, f z ∂ellipticMeanSpectrumMeasure N c) =
      (N : ℝ)⁻¹ * ∑ k : Fin (N : ℕ), (∫ z, f z * ‖(heatHermite N c k).eval z‖ ^ 2
        ∂ellipticParticleReference N c) / ellipticHermiteNormSq N k := by
  have hI (k : Fin (N : ℕ)) :
      Integrable (fun z => f z * ‖(heatHermite N c k).eval z‖ ^ 2)
        (ellipticParticleReference N c) := by
    have hbase := (integrable_ellipticScalarGaussian_polynomial_mul_star
      (1 / (N : ℝ)) (c / (N : ℂ)) (heatHermite N c k) (heatHermite N c k)).re
    change Integrable (fun z => ((heatHermite N c k).eval z *
      star ((heatHermite N c k).eval z)).re) (ellipticParticleReference N c) at hbase
    simp_rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] at hbase
    refine (hbase.const_mul M).mono' ?_ ?_
    · apply (hf.mul _).aestronglyMeasurable
      fun_prop
    · filter_upwards with z
      rw [norm_mul, Real.norm_eq_abs (‖_‖ ^ 2), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hM z) (sq_nonneg _)
  rw [integral_ellipticMeanSpectrumMeasure_eq_integral_diagonal N c hc f]
  congr 1
  simp_rw [ellipticProjectionKernel_diagonal_re,
    ← Fin.sum_univ_eq_sum_range (fun n : ℕ => ‖(heatHermite N c n).eval _‖ ^ 2 /
      ellipticHermiteNormSq N n) (N : ℕ), Finset.mul_sum, ← mul_div_assoc]
  rw [integral_finsetSum Finset.univ (fun k _ => (hI k).div_const _)]
  simp_rw [integral_div]

/-- Every ensemble coordinate has the same one-particle marginal. -/
theorem map_ellipticPolynomialEnsemble_eval_eq_ellipticMeanSpectrumMeasure
    (N : Size) (c : ℂ) (i : Fin (N : ℕ)) :
    (ellipticPolynomialEnsemble N c).map (fun y => y i) = ellipticMeanSpectrumMeasure N c := by
  classical
  let i₀ := Fin.cast (size_pred_add_one N) (Fin.last ((N : ℕ) - 1))
  let s := Equiv.swap i₀ i
  let e := fun y : Fin (N : ℕ) → ℂ => y ∘ s
  have he : MeasurePreserving e (ellipticPolynomialEnsemble N c)
      (ellipticPolynomialEnsemble N c) := ellipticPolynomialEnsemble_measurePreserving_perm N c s
  have hcomp : (fun y : Fin (N : ℕ) → ℂ => y i₀) ∘ e = fun y => y i := by
    funext y
    simp [e, s, Function.comp_def]
  rw [← hcomp, ← Measure.map_map (measurable_pi_apply _) he.measurable, he.map_eq]
  rfl

/-- Expected empirical tests in the finite ensemble are the one-particle integrals. -/
theorem integral_ellipticMeanSpectrumMeasure_eq_integral_ensemble_average (N : Size) (c : ℂ)
    (f : ℂ → ℝ) (hf : Measurable f) (hI : Integrable f (ellipticMeanSpectrumMeasure N c)) :
    (∫ z, f z ∂ellipticMeanSpectrumMeasure N c) =
      ∫ y, (N : ℝ)⁻¹ * (∑ i : Fin (N : ℕ), f (y i)) ∂ellipticPolynomialEnsemble N c := by
  have hIeval (i : Fin (N : ℕ)) :
      Integrable (fun y : Fin (N : ℕ) → ℂ => f (y i)) (ellipticPolynomialEnsemble N c) := by
    rw [← map_ellipticPolynomialEnsemble_eval_eq_ellipticMeanSpectrumMeasure N c i] at hI
    exact hI.comp_measurable (measurable_pi_apply i)
  have hintegral (i : Fin (N : ℕ)) :
      (∫ y, f (y i) ∂ellipticPolynomialEnsemble N c) = ∫ z, f z ∂ellipticMeanSpectrumMeasure N c := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
      map_ellipticPolynomialEnsemble_eval_eq_ellipticMeanSpectrumMeasure N c i]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hIeval i)]
  simp_rw [hintegral]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  field_simp

/-- An ordered tuple of characteristic roots gives the integral against the empirical measure. -/
theorem integral_eigenvalueMeasure_of_root_tuple (N : Size) (B : Mat N)
    (y : Fin (N : ℕ) → ℂ) (hy : B.charpoly.roots = Finset.univ.val.map y) (f : ℂ → ℝ) :
    (∫ z, f z ∂eigenvalueMeasure N B) = (N : ℝ)⁻¹ * ∑ i : Fin (N : ℕ), f (y i) := by
  have h : eigenvalueMeasure N B = ((N : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ i : Fin (N : ℕ), Measure.dirac (y i) := by
    simp only [eigenvalueMeasure, zeroMeasure, hy, Multiset.map_map, Function.comp_def]
    rfl
  rw [h, integral_smul_measure, integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, integral_dirac]

/-- The one-particle law is the expectation of the actual finite-matrix empirical measure. -/
theorem EllipticGaussian.integrable_and_integral_eigenvalueMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size}
    {c : ℂ} {A : Ω → Mat N} (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1)
    (f : ℂ → ℝ) (hf : Measurable f) (hI : Integrable f (ellipticMeanSpectrumMeasure N c)) :
    Integrable (fun ω => ∫ z, f z ∂eigenvalueMeasure N (A ω)) P ∧
      (∫ z, f z ∂ellipticMeanSpectrumMeasure N c) =
        ∫ ω, ∫ z, f z ∂eigenvalueMeasure N (A ω) ∂P := by
  let _ : IsProbabilityMeasure (P.map A) :=
    hA.map_eq_finiteEllipticGaussianLaw.symm ▸ finiteEllipticGaussianLaw_probability N 1 c
  let _ : IsProbabilityMeasure P :=
    Measure.isProbabilityMeasure_of_map (μ := P) (f := A) hA.measurable.aemeasurable
  obtain ⟨e, he, hr, hordered⟩ := hA.exists_orderedEigenvalueLaw hc
  let S := Equiv.Perm (Fin (N : ℕ))
  let μ := (uniformSchurPermutationMeasure (N : ℕ)).prod P
  let sample (p : S × Ω) := e p.2 ∘ p.1.symm
  let avg (y : Fin (N : ℕ) → ℂ) := (N : ℝ)⁻¹ * ∑ i : Fin (N : ℕ), f (y i)
  have hm : Measurable avg := by
    unfold avg
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i))
  have hsample : Measurable sample := (measurable_schurUniformPermutationSample _).comp
    (measurable_fst.prodMk (he.comp measurable_snd))
  have hmap : μ.map sample = ellipticPolynomialEnsemble N c :=
    map_uniformSchurPermutation_orderedTuple P N c e he hordered
  have hsnd : MeasurePreserving (Prod.snd : S × Ω → Ω) μ P :=
    measurePreserving_snd (μ := uniformSchurPermutationMeasure (N : ℕ)) (ν := P)
  have hperm : avg ∘ sample = (avg ∘ e) ∘ (Prod.snd : S × Ω → Ω) := by
    funext p
    change (N : ℝ)⁻¹ * (∑ i : Fin (N : ℕ), f (e p.2 (p.1.symm i))) =
      (N : ℝ)⁻¹ * (∑ i : Fin (N : ℕ), f (e p.2 i))
    rw [Equiv.sum_comp p.1.symm (fun i => f (e p.2 i))]
  have hIeval (i : Fin (N : ℕ)) :
      Integrable (fun y : Fin (N : ℕ) → ℂ => f (y i)) (ellipticPolynomialEnsemble N c) := by
    rw [← map_ellipticPolynomialEnsemble_eval_eq_ellipticMeanSpectrumMeasure N c i] at hI
    exact hI.comp_measurable (measurable_pi_apply i)
  have hIavg : Integrable avg (μ.map sample) := by
    rw [hmap]
    exact (integrable_finsetSum Finset.univ (fun i _ => hIeval i)).const_mul _
  have hIprod : Integrable ((avg ∘ e) ∘ Prod.snd) μ := by
    rw [← hperm]
    exact hIavg.comp_measurable hsample
  have hIordered : Integrable (avg ∘ e) P := by
    rw [← hsnd.map_eq]
    exact (integrable_map_measure (hm.comp he).aestronglyMeasurable measurable_snd.aemeasurable).mpr hIprod
  have hroot : (avg ∘ e) =ᵐ[P] fun ω => ∫ z, f z ∂eigenvalueMeasure N (A ω) := by
    filter_upwards [hr] with ω hω
    exact (integral_eigenvalueMeasure_of_root_tuple N (A ω) (e ω) hω.2 f).symm
  refine ⟨hIordered.congr hroot, ?_⟩
  calc
    _ = ∫ y, avg y ∂ellipticPolynomialEnsemble N c :=
      integral_ellipticMeanSpectrumMeasure_eq_integral_ensemble_average N c f hf hI
    _ = ∫ p, (avg ∘ sample) p ∂μ := by
      rw [← hmap]
      exact integral_map hsample.aemeasurable hm.aestronglyMeasurable
    _ = ∫ p, ((avg ∘ e) ∘ Prod.snd) p ∂μ := by rw [hperm]
    _ = ∫ ω, (avg ∘ e) ω ∂P := by
      rw [← hsnd.map_eq]
      exact (integral_map measurable_snd.aemeasurable (hm.comp he).aestronglyMeasurable).symm
    _ = _ := integral_congr_ae hroot

/-- The expected empirical test identity for bounded continuous real functions. -/
theorem EllipticGaussian.integral_boundedContinuous_eigenvalueMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size}
    {c : ℂ} {A : Ω → Mat N} (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1)
    (f : BoundedContinuousFunction ℂ ℝ) :
    (∫ z, f z ∂ellipticMeanSpectrumMeasure N c) =
      ∫ ω, ∫ z, f z ∂eigenvalueMeasure N (A ω) ∂P := by
  let _ := isProbabilityMeasure_ellipticMeanSpectrumMeasure N c hc
  have hI : Integrable f (ellipticMeanSpectrumMeasure N c) :=
    (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall f.norm_coe_le_norm)
  exact (hA.integrable_and_integral_eigenvalueMeasure hc f f.continuous.measurable hI).2

end HeatFlow
