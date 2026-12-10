module

public import HeatFlow.SchurUpperVolume
public import HeatFlow.SchurChartJacobian
public import HeatFlow.SchurMatrixCoordinateLaw
public import HeatFlow.EllipticPolynomialEnsembleDensity

/-! Weighted integration on one measurable injective Schur chart.
The global atlas, covering multiplicities and chart summation are separate. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace HeatFlow

/-- Diagonal coordinates among the upper triangular parameters. -/
def schurUpperDiagonalCoordinates {n : ℕ} (h : SchurUpperIndex n → ℂ) : Fin n → ℂ :=
  (schurUpperSplit h).1

/-- Strict upper coordinates among the upper triangular parameters. -/
def schurUpperStrictCoordinates {n : ℕ} (h : SchurUpperIndex n → ℂ) :
    SchurStrictUpperIndex n → ℂ := (schurUpperSplit h).2

theorem continuous_schurUpperDiagonalCoordinates {n : ℕ} :
    Continuous (schurUpperDiagonalCoordinates (n := n)) :=
  (schurUpperSplit.toContinuousLinearEquiv.continuous).fst

theorem continuous_schurUpperStrictCoordinates {n : ℕ} :
    Continuous (schurUpperStrictCoordinates (n := n)) :=
  (schurUpperSplit.toContinuousLinearEquiv.continuous).snd

/-- Rectangular angular/diagonal domain, with unrestricted strict upper parameters. -/
def schurChartProductDomain {n : ℕ} (B : Set (SchurLowerIndex n → ℂ))
    (D : Set (Fin n → ℂ)) : Set (SchurCoordinates n) :=
  B ×ˢ (schurUpperDiagonalCoordinates ⁻¹' D)

theorem measurableSet_schurChartProductDomain {n : ℕ}
    {B : Set (SchurLowerIndex n → ℂ)} {D : Set (Fin n → ℂ)}
    (hB : MeasurableSet B) (hD : MeasurableSet D) :
    MeasurableSet (schurChartProductDomain B D) :=
  hB.prod (hD.preimage continuous_schurUpperDiagonalCoordinates.measurable)

/-- Exact weighted Fubini separation of the upper coordinate volume. -/
theorem lintegral_schurUpperSplit {n : ℕ} (D : Set (Fin n → ℂ))
    (hD : MeasurableSet D) (b : (Fin n → ℂ) → ℝ≥0∞)
    (c : (SchurStrictUpperIndex n → ℂ) → ℝ≥0∞) (hb : Measurable b) (hc : Measurable c) :
    (∫⁻ h in schurUpperDiagonalCoordinates ⁻¹' D,
      b (schurUpperDiagonalCoordinates h) * c (schurUpperStrictCoordinates h)) =
      (∫⁻ z in D, b z) * (∫⁻ u, c u) := by
  have hf : Measurable (fun p : (Fin n → ℂ) × (SchurStrictUpperIndex n → ℂ) =>
      b p.1 * c p.2) := (hb.comp measurable_fst).mul (hc.comp measurable_snd)
  have hh := (measurePreserving_schurUpperSplit n).setLIntegral_comp_preimage
    (hD.prod MeasurableSet.univ) hf
  have he : schurUpperSplit ⁻¹' (D ×ˢ (Set.univ : Set (SchurStrictUpperIndex n → ℂ))) =
      schurUpperDiagonalCoordinates ⁻¹' D := by ext h; simp [schurUpperDiagonalCoordinates]
  rw [he] at hh
  change (∫⁻ h in schurUpperDiagonalCoordinates ⁻¹' D,
      b (schurUpperDiagonalCoordinates h) * c (schurUpperStrictCoordinates h)) = _ at hh
  rw [hh]
  change (∫⁻ p in D ×ˢ (Set.univ : Set (SchurStrictUpperIndex n → ℂ)),
      b p.1 * c p.2 ∂(volume.prod volume)) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  exact lintegral_prod_mul hb.aemeasurable hc.aemeasurable

/-- Product volume separates the angular, diagonal and strict-upper factors with no scaling. -/
theorem lintegral_schurChartProductDomain {n : ℕ}
    (B : Set (SchurLowerIndex n → ℂ)) (D : Set (Fin n → ℂ))
    (_hB : MeasurableSet B) (hD : MeasurableSet D)
    (a : (SchurLowerIndex n → ℂ) → ℝ≥0∞) (b : (Fin n → ℂ) → ℝ≥0∞)
    (c : (SchurStrictUpperIndex n → ℂ) → ℝ≥0∞)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    (∫⁻ p in schurChartProductDomain B D,
      a p.1 * (b (schurUpperDiagonalCoordinates p.2) *
        c (schurUpperStrictCoordinates p.2))) =
      (∫⁻ k in B, a k) * (∫⁻ z in D, b z) * (∫⁻ u, c u) := by
  change (∫⁻ p in B ×ˢ (schurUpperDiagonalCoordinates ⁻¹' D),
      a p.1 * (b (schurUpperDiagonalCoordinates p.2) *
        c (schurUpperStrictCoordinates p.2)) ∂(volume.prod volume)) = _
  rw [← Measure.prod_restrict]
  rw [lintegral_prod_mul (f := a)
    (g := fun h => b (schurUpperDiagonalCoordinates h) * c (schurUpperStrictCoordinates h))
    ha.aemeasurable
    (((hb.comp continuous_schurUpperDiagonalCoordinates.measurable).mul
      (hc.comp continuous_schurUpperStrictCoordinates.measurable)).aemeasurable)]
  rw [lintegral_schurUpperSplit D hD b c hb hc, mul_assoc]

/-- Unnormalized diagonal eigenvalue weight, relative to product complex Lebesgue measure. -/
def schurDiagonalEllipticWeight (N : Size) (v : ℝ) (c : ℂ)
    (z : Fin (N : ℕ) → ℂ) : ℝ :=
  ‖(Matrix.vandermonde z).det‖ ^ 2 *
    ∏ i : Fin (N : ℕ), ellipticEntryDensity N v c (z i)

theorem continuous_schurDiagonalEllipticWeight (N : Size) (v : ℝ) (c : ℂ) :
    Continuous (schurDiagonalEllipticWeight N v c) := by
  unfold schurDiagonalEllipticWeight
  have hv : Continuous (fun z : Fin (N : ℕ) → ℂ => Matrix.vandermonde z) :=
    continuous_matrix fun i j => by simp only [Matrix.vandermonde_apply]; fun_prop
  exact (hv.matrix_det.norm.pow 2).mul (continuous_finsetProd _ fun i _ =>
    (continuous_ellipticEntryDensity N v c).comp (continuous_apply i))

theorem schurDiagonalEllipticWeight_nonneg (N : Size) (v : ℝ) (c : ℂ)
    (z : Fin (N : ℕ) → ℂ) : 0 ≤ schurDiagonalEllipticWeight N v c z :=
  mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => ellipticEntryDensity_nonneg N v c (z i))

theorem continuous_ellipticSchurUpperFactor (N : Size) (v : ℝ) (c : ℂ) :
    Continuous (ellipticSchurUpperFactor N v c) := by
  unfold ellipticSchurUpperFactor schurStrictUpperGaussian
  fun_prop

/-- Explicit finite strict-upper mass in nonnegative integral form. -/
theorem lintegral_ellipticSchurUpperFactor (N : Size) (v : ℝ) (c : ℂ) (hc : ‖c‖ < v) :
    (∫⁻ u, ENNReal.ofReal (ellipticSchurUpperFactor N v c u)) =
      ENNReal.ofReal (((N : ℝ) / (Real.pi * v)) ^ (N : ℕ).choose 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ellipticSchurUpperFactor N v c hc)
    (Filter.Eventually.of_forall (ellipticSchurUpperFactor_nonneg N v c)),
    integral_ellipticSchurUpperFactor_simplified N v c hc]

@[simp] theorem schurUpperDiagonalCoordinates_eq_entries {n : ℕ}
    (h : SchurUpperIndex n → ℂ) :
    schurUpperDiagonalCoordinates h = fun i => schurUpperOfCoordinates h i i := by
  funext i
  simp [schurUpperDiagonalCoordinates, schurUpperSplit, schurUpperOfCoordinates_apply]

@[simp] theorem schurUpperMatrix_split {n : ℕ} (h : SchurUpperIndex n → ℂ) :
    schurUpperMatrix (schurUpperDiagonalCoordinates h) (schurUpperStrictCoordinates h) =
      schurUpperOfCoordinates h := by
  unfold schurUpperMatrix schurUpperDiagonalCoordinates schurUpperStrictCoordinates
  rw [Prod.eta, schurUpperSplit.symm_apply_apply]

/-- The actual matrix density on a chart is the triangular density, by unitary invariance. -/
theorem ellipticMatrixDensity_schurChart (N : Size) (v : ℝ) (c : ℂ)
    (Q : unitary (Mat N)) (p : SchurCoordinates (N : ℕ)) :
    ellipticMatrixDensity N v c
      ((schurMatrixMeasurableEquiv N).symm (schurExponentialCoordinateMap Q p)) =
      ellipticMatrixDensity N v c (schurUpperOfCoordinates p.2) := by
  change ellipticMatrixDensity N v c
    ((schurMatrixCoordinates (n := (N : ℕ))).symm
      (schurMatrixCoordinates ((Q : Mat N) * schurExponentialMap p * star (Q : Mat N)))) = _
  rw [LinearEquiv.symm_apply_apply,
    ellipticMatrixDensity_unitary_similar N v c _ Q, schurExponentialMap_eq_unitary,
    ellipticMatrixDensity_unitary_similar N v c _ (schurExponentialFrame p.1)]

/-- Pointwise separation of the actual chart Jacobian and matrix density. -/
theorem schurChartJacobian_mul_density (N : Size) (v : ℝ) (c : ℂ)
    (Q : unitary (Mat N)) (p : SchurCoordinates (N : ℕ)) :
    ENNReal.ofReal (schurAngularJacobian p.1 *
      ‖(Matrix.vandermonde (fun i => schurUpperOfCoordinates p.2 i i)).det‖ ^ 2) *
      ENNReal.ofReal (ellipticMatrixDensity N v c
        ((schurMatrixMeasurableEquiv N).symm (schurExponentialCoordinateMap Q p))) =
      ENNReal.ofReal (schurAngularJacobian p.1) *
        (ENNReal.ofReal (schurDiagonalEllipticWeight N v c (schurUpperDiagonalCoordinates p.2)) *
          ENNReal.ofReal (ellipticSchurUpperFactor N v c (schurUpperStrictCoordinates p.2))) := by
  have hJ : 0 ≤ schurAngularJacobian p.1 := abs_nonneg _
  have hw := schurDiagonalEllipticWeight_nonneg N v c (schurUpperDiagonalCoordinates p.2)
  have he : (schurAngularJacobian p.1 *
      ‖(Matrix.vandermonde (fun i => schurUpperOfCoordinates p.2 i i)).det‖ ^ 2) *
      ellipticMatrixDensity N v c
        ((schurMatrixMeasurableEquiv N).symm (schurExponentialCoordinateMap Q p)) =
      schurAngularJacobian p.1 *
        (schurDiagonalEllipticWeight N v c (schurUpperDiagonalCoordinates p.2) *
          ellipticSchurUpperFactor N v c (schurUpperStrictCoordinates p.2)) := by
    rw [ellipticMatrixDensity_schurChart N v c Q p,
      ← schurUpperMatrix_split p.2, ellipticMatrixDensity_schurUpperMatrix]
    simp only [schurUpperMatrix_diagonal]
    unfold schurDiagonalEllipticWeight
    ring
  rw [← ENNReal.ofReal_mul (mul_nonneg hJ (sq_nonneg _)), he,
    ENNReal.ofReal_mul hJ, ENNReal.ofReal_mul hw]

/-- Per-chart weighted Fubini for the actual split-coordinate matrix law.
`g` is the ambient observable and agrees on this chart with the diagonal observable `f`.
The only chart hypotheses are measurability of the angular/diagonal domains and injectivity. -/
theorem lintegral_actualMatrixLaw_schurChart (N : Size) (v : ℝ) (c : ℂ) (hc : ‖c‖ < v)
    (Q : unitary (Mat N))
    (B : Set (SchurLowerIndex (N : ℕ) → ℂ)) (D : Set (Fin (N : ℕ) → ℂ))
    (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hinj : Set.InjOn (schurExponentialCoordinateMap Q) (schurChartProductDomain B D))
    (g : SchurCoordinates (N : ℕ) → ℝ≥0∞) (hg : Measurable g)
    (f : (Fin (N : ℕ) → ℂ) → ℝ≥0∞) (hf : Measurable f)
    (hgf : ∀ p ∈ schurChartProductDomain B D,
      g (schurExponentialCoordinateMap Q p) = f (schurUpperDiagonalCoordinates p.2)) :
    (∫⁻ y in schurExponentialCoordinateMap Q '' schurChartProductDomain B D, g y
      ∂(finiteEllipticGaussianLaw N v c).map (schurMatrixMeasurableEquiv N)) =
      (∫⁻ k in B, ENNReal.ofReal (schurAngularJacobian k)) *
        ENNReal.ofReal (((N : ℝ) / (Real.pi * v)) ^ (N : ℕ).choose 2) *
          (∫⁻ z in D, f z * ENNReal.ofReal (schurDiagonalEllipticWeight N v c z)) := by
  have hs := measurableSet_schurChartProductDomain hB hD
  have himg : MeasurableSet (schurExponentialCoordinateMap Q '' schurChartProductDomain B D) := by
    rw [← Set.range_domRestrict]
    exact (measurableEmbedding_schurExponentialCoordinateMap Q hs hinj).measurableSet_range
  have hρ : Measurable (fun y => ENNReal.ofReal
      (ellipticMatrixDensity N v c ((schurMatrixMeasurableEquiv N).symm y))) :=
    ((continuous_ellipticMatrixDensity N v c).measurable.comp
      (schurMatrixMeasurableEquiv N).symm.measurable).ennreal_ofReal
  rw [finiteEllipticGaussianLaw_map_schurMatrixMeasurableEquiv N v c hc,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hρ hg himg,
    lintegral_image_schurExponentialCoordinateMap Q hs hinj]
  have he : (∫⁻ p in schurChartProductDomain B D,
      ENNReal.ofReal (schurAngularJacobian p.1 *
        ‖(Matrix.vandermonde (fun i => schurUpperOfCoordinates p.2 i i)).det‖ ^ 2) *
        ((fun y => ENNReal.ofReal (ellipticMatrixDensity N v c
          ((schurMatrixMeasurableEquiv N).symm y))) * g) (schurExponentialCoordinateMap Q p)) =
      ∫⁻ p in schurChartProductDomain B D,
        ENNReal.ofReal (schurAngularJacobian p.1) *
          ((f (schurUpperDiagonalCoordinates p.2) *
            ENNReal.ofReal (schurDiagonalEllipticWeight N v c (schurUpperDiagonalCoordinates p.2))) *
            ENNReal.ofReal (ellipticSchurUpperFactor N v c (schurUpperStrictCoordinates p.2))) := by
    apply setLIntegral_congr_fun hs
    intro p hp
    simp only [Pi.mul_apply]
    rw [hgf p hp]
    calc
      _ = (ENNReal.ofReal (schurAngularJacobian p.1 *
          ‖(Matrix.vandermonde (fun i => schurUpperOfCoordinates p.2 i i)).det‖ ^ 2) *
          ENNReal.ofReal (ellipticMatrixDensity N v c
            ((schurMatrixMeasurableEquiv N).symm (schurExponentialCoordinateMap Q p)))) *
            f (schurUpperDiagonalCoordinates p.2) := by ac_rfl
      _ = _ := by rw [schurChartJacobian_mul_density]; ac_rfl
  rw [he, lintegral_schurChartProductDomain B D hB hD
    (fun k => ENNReal.ofReal (schurAngularJacobian k))
    (fun z => f z * ENNReal.ofReal (schurDiagonalEllipticWeight N v c z))
    (fun u => ENNReal.ofReal (ellipticSchurUpperFactor N v c u))
    continuous_schurAngularJacobian.measurable.ennreal_ofReal
    (hf.mul (continuous_schurDiagonalEllipticWeight N v c).measurable.ennreal_ofReal)
    (continuous_ellipticSchurUpperFactor N v c).measurable.ennreal_ofReal,
    lintegral_ellipticSchurUpperFactor N v c hc]
  ac_rfl

/-- At variance one the diagonal weight is the exact constructed ensemble density,
multiplied by the known finite Vandermonde normalization. -/
theorem schurDiagonalEllipticWeight_eq_ensemble (N : Size) (c : ℂ)
    (z : Fin (N : ℕ) → ℂ) :
    schurDiagonalEllipticWeight N 1 c z =
      ellipticEnsembleNormalization N * ellipticEnsembleLebesgueDensity N c z := by
  have he (w : ℂ) : ellipticEntryDensity N 1 c w = ellipticParticleLebesgueDensity N c w := by
    simp [ellipticEntryDensity, ellipticParticleLebesgueDensity]
  simp only [schurDiagonalEllipticWeight, he, ellipticEnsembleLebesgueDensity,
    ellipticEnsembleDensity]
  field_simp [ne_of_gt (ellipticEnsembleNormalization_pos N)]

/-- The diagonal weighted volume integral is the actual candidate ensemble integral. -/
theorem lintegral_schurDiagonalEllipticWeight_eq_ensemble (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (D : Set (Fin (N : ℕ) → ℂ)) (hD : MeasurableSet D)
    (f : (Fin (N : ℕ) → ℂ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in D, f z * ENNReal.ofReal (schurDiagonalEllipticWeight N 1 c z)) =
      ENNReal.ofReal (ellipticEnsembleNormalization N) *
        (∫⁻ z in D, f z ∂ellipticPolynomialEnsemble N c) := by
  rw [ellipticPolynomialEnsemble_eq_withDensity_volume N c hc,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (continuous_ellipticEnsembleLebesgueDensity N c).measurable.ennreal_ofReal hf hD,
    ← lintegral_const_mul _
      (((continuous_ellipticEnsembleLebesgueDensity N c).measurable.ennreal_ofReal).mul hf)]
  apply setLIntegral_congr_fun hD
  intro z hz
  change f z * ENNReal.ofReal (schurDiagonalEllipticWeight N 1 c z) =
    ENNReal.ofReal (ellipticEnsembleNormalization N) *
      (ENNReal.ofReal (ellipticEnsembleLebesgueDensity N c z) * f z)
  rw [schurDiagonalEllipticWeight_eq_ensemble,
    ENNReal.ofReal_mul (ellipticEnsembleNormalization_pos N).le]
  ac_rfl

/-- Exact variance-one per-chart identity against the constructed candidate ensemble.
The prefactor depends on the angular chart and size, and is independent of diagonal parameters. -/
theorem lintegral_actualMatrixLaw_schurChart_eq_ensemble (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    (Q : unitary (Mat N))
    (B : Set (SchurLowerIndex (N : ℕ) → ℂ)) (D : Set (Fin (N : ℕ) → ℂ))
    (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hinj : Set.InjOn (schurExponentialCoordinateMap Q) (schurChartProductDomain B D))
    (g : SchurCoordinates (N : ℕ) → ℝ≥0∞) (hg : Measurable g)
    (f : (Fin (N : ℕ) → ℂ) → ℝ≥0∞) (hf : Measurable f)
    (hgf : ∀ p ∈ schurChartProductDomain B D,
      g (schurExponentialCoordinateMap Q p) = f (schurUpperDiagonalCoordinates p.2)) :
    (∫⁻ y in schurExponentialCoordinateMap Q '' schurChartProductDomain B D, g y
      ∂(finiteEllipticGaussianLaw N 1 c).map (schurMatrixMeasurableEquiv N)) =
      ((∫⁻ k in B, ENNReal.ofReal (schurAngularJacobian k)) *
        ENNReal.ofReal (((N : ℝ) / Real.pi) ^ (N : ℕ).choose 2) *
          ENNReal.ofReal (ellipticEnsembleNormalization N)) *
            (∫⁻ z, f z ∂(ellipticPolynomialEnsemble N c).restrict D) := by
  rw [lintegral_actualMatrixLaw_schurChart N 1 c hc Q B D hB hD hinj g hg f hf hgf,
    lintegral_schurDiagonalEllipticWeight_eq_ensemble N c hc D hD f hf]
  simp only [mul_one]
  ac_rfl

end HeatFlow
