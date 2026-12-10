module

public import HeatFlow.LogKernelFundamental
public import HeatFlow.PlanarInteriorSmoothTests
public import HeatFlow.PlanarQuadraticCompletion
public import HeatFlow.EllipticLogPotentialDistribution

/-! Local L¹ convergence of actual log-polynomial potentials gives convergence
of the multiplicity-preserving empirical zero probabilities. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Set Filter TopologicalSpace
open scoped Topology Distributions

namespace HeatFlow

/-- Compact smooth Laplacian pairings are controlled by the literal local L¹ error. -/
theorem exists_planeTestLaplacian_L1_bound (φ : PlaneTestFunction) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : ℂ → ℝ,
      IntegrableOn f (tsupport (φ : ℂ → ℝ)) volume →
      |∫ z : ℂ, f z * planeTestLaplacian φ z| ≤
        M * ∫ z in tsupport (φ : ℂ → ℝ), |f z| := by
  obtain ⟨M, hM⟩ := (planeTestLaplacian φ).continuous.bounded_above_of_compact_support
    (planeTestLaplacian φ).hasCompactSupport
  have hM0 : 0 ≤ M := (norm_nonneg (planeTestLaplacian φ 0)).trans (hM 0)
  refine ⟨M, hM0, ?_⟩
  intro f hf
  have hzero (z : ℂ) (hz : z ∉ tsupport (φ : ℂ → ℝ)) :
      f z * planeTestLaplacian φ z = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_planeTestLaplacian_subset φ h)), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hb := norm_integral_le_of_norm_le
    (f := fun z : ℂ => f z * planeTestLaplacian φ z) (hf.norm.const_mul M) (ae_of_all _ (fun z => by
    rw [norm_mul]
    calc
      ‖f z‖ * ‖planeTestLaplacian φ z‖ ≤ ‖f z‖ * M :=
        mul_le_mul_of_nonneg_left (hM z) (norm_nonneg _)
      _ = M * ‖f z‖ := mul_comm _ _))
  rw [integral_const_mul] at hb
  simpa only [Real.norm_eq_abs] using hb

/-- Actual scalar integral form of Eq. (21), with the correct normalized zero measure. -/
theorem integral_polynomialLogPotential_planeTestLaplacian
    (N : Size) {p : Polynomial ℂ} (hp : p.Monic) (hdegree : p.natDegree = (N : ℕ))
    (φ : PlaneTestFunction) :
    (∫ z : ℂ, polynomialLogPotential N p z * planeTestLaplacian φ z) =
      2 * Real.pi * ∫ z, φ z ∂zeroMeasure N p := by
  let _ : IsProbabilityMeasure (zeroMeasure N p) := isProbabilityMeasure_zeroMeasure N p hdegree
  have hh := congrArg (fun T : PlaneDistribution => T φ)
    (polynomialLogDistribution_laplacian_eq_zeroMeasure N hp)
  rw [planeDistributionLaplacian_apply, polynomialLogDistribution,
    Distribution.ofFun_apply ((locallyIntegrable_polynomialLogPotential N hp).locallyIntegrableOn _)] at hh
  rw [smul_apply,
    Distribution.ofFun_apply (f := (1 : ℂ → ℝ)) (locallyIntegrableOn_const (μ := zeroMeasure N p) (1 : ℝ))] at hh
  simpa only [smul_eq_mul, Pi.one_apply, mul_one, one_mul, mul_comm] using hh

/-- Literal local L¹ convergence of the actual normalized logarithmic polynomials. -/
def PlanarLogPotentialLocalL1 (p : Size → Polynomial ℂ) (V : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U →
    Tendsto (fun N : Size => ∫ z in K, |polynomialLogPotential N (p N) z - V z|)
      atTop (𝓝 0)

/-- Local L¹ convergence controls every compact smooth Laplacian pairing. -/
theorem tendsto_polynomialLogPotential_planeTestLaplacian_of_localL1
    (p : Size → Polynomial ℂ) (hp : ∀ N, (p N).Monic)
    (V : ℂ → ℝ) (hV : Continuous V) (U : Set ℂ)
    (hlocal : PlanarLogPotentialLocalL1 p V U)
    (φ : PlaneTestFunction) (hφ : tsupport (φ : ℂ → ℝ) ⊆ U) :
    Tendsto (fun N : Size => ∫ z : ℂ, polynomialLogPotential N (p N) z * planeTestLaplacian φ z)
      atTop (𝓝 (∫ z : ℂ, V z * planeTestLaplacian φ z)) := by
  obtain ⟨M, hM0, hM⟩ := exists_planeTestLaplacian_L1_bound φ
  have herr (N : Size) : IntegrableOn (fun z => polynomialLogPotential N (p N) z - V z)
      (tsupport (φ : ℂ → ℝ)) volume :=
    ((locallyIntegrable_polynomialLogPotential N (hp N)).integrableOn_isCompact φ.hasCompactSupport).sub
      (hV.continuousOn.integrableOn_compact φ.hasCompactSupport)
  have hzero : Tendsto (fun N : Size =>
      |∫ z : ℂ, (polynomialLogPotential N (p N) z - V z) * planeTestLaplacian φ z|)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) (fun N => hM _ (herr N))
    simpa only [mul_zero] using
      (hlocal (tsupport (φ : ℂ → ℝ)) φ.hasCompactSupport hφ).const_mul M
  have hiV : Integrable (fun z => V z * planeTestLaplacian φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      (planeTestLaplacian φ).integrable_smul (hV.locallyIntegrable.locallyIntegrableOn _)
  have hi (N : Size) : Integrable (fun z => polynomialLogPotential N (p N) z *
      planeTestLaplacian φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      (planeTestLaplacian φ).integrable_smul
        ((locallyIntegrable_polynomialLogPotential N (hp N)).locallyIntegrableOn _)
  have he (N : Size) : (∫ z : ℂ, (polynomialLogPotential N (p N) z - V z) *
      planeTestLaplacian φ z) =
      (∫ z : ℂ, polynomialLogPotential N (p N) z * planeTestLaplacian φ z) -
        ∫ z : ℂ, V z * planeTestLaplacian φ z := by
    simp_rw [sub_mul]
    exact integral_sub (hi N) hiV
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [he, Real.norm_eq_abs] using hzero

/-- The local L¹ endpoint for actual empirical zeros, with the target Laplacian identity explicit. -/
theorem weakly_zeroMeasure_of_localL1_and_planeTest_identity
    (p : Size → Polynomial ℂ) (hp : ∀ N, (p N).Monic)
    (hdegree : ∀ N, (p N).natDegree = (N : ℕ))
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (U : Set ℂ) (hU : IsOpen U) (hmass : μ Uᶜ = 0)
    (V : ℂ → ℝ) (hV : Continuous V) (hlocal : PlanarLogPotentialLocalL1 p V U)
    (hLap : ∀ φ : PlaneTestFunction, tsupport (φ : ℂ → ℝ) ⊆ U →
      (∫ z : ℂ, V z * planeTestLaplacian φ z) = 2 * Real.pi * ∫ z, φ z ∂μ) :
    Weakly atTop (fun N : Size => zeroMeasure N (p N)) μ := by
  let _ : ∀ N : Size, IsProbabilityMeasure (zeroMeasure N (p N)) :=
    fun N => isProbabilityMeasure_zeroMeasure N (p N) (hdegree N)
  apply weakly_of_planeTest_integrals_on_open atTop μ (fun N => zeroMeasure N (p N)) U hU hmass
  intro φ hφ
  have hh := tendsto_polynomialLogPotential_planeTestLaplacian_of_localL1 p hp V hV U hlocal φ hφ
  simp_rw [integral_polynomialLogPotential_planeTestLaplacian _ (hp _) (hdegree _) φ] at hh
  rw [hLap φ hφ] at hh
  have hn : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  simpa only [← mul_assoc, inv_mul_cancel₀ hn, one_mul] using hh.const_mul (2 * Real.pi)⁻¹

/-- Actual strict elliptic zero-law limit from local L¹ convergence to the source quadratic potential.
No target distribution identity or interior-mass premise remains. -/
theorem weakly_zeroMeasure_elliptic_of_localL1
    (p : Size → Polynomial ℂ) (hp : ∀ N, (p N).Monic)
    (hdegree : ∀ N, (p N).natDegree = (N : ℕ)) (c : ℂ) (hc : ‖c‖ < 1)
    (hlocal : PlanarLogPotentialLocalL1 p (planarEllipseQuadraticPotential c)
      (interior (ellipse 1 c))) :
    Weakly atTop (fun N : Size => zeroMeasure N (p N)) (ellipticMeasure 1 c) := by
  let _ : IsProbabilityMeasure (ellipticMeasure 1 c) := ellipticMeasure_probability 1 c zero_lt_one hc
  have hV : Continuous (planarEllipseQuadraticPotential c) := by
    unfold planarEllipseQuadraticPotential
    exact (continuous_ellipticScalarQuadratic 1 c 0).div_const 2 |>.sub continuous_const
  exact weakly_zeroMeasure_of_localL1_and_planeTest_identity p hp hdegree (ellipticMeasure 1 c)
    (interior (ellipse 1 c)) isOpen_interior (ellipticMeasure_compl_interior 1 c zero_lt_one hc)
    (planarEllipseQuadraticPotential c) hV hlocal
    (integral_planarEllipseQuadraticPotential_planeTestLaplacian_of_interior c hc)

end HeatFlow
