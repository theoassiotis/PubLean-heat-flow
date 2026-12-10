module

public import HeatFlow.PolynomialLogDistribution
public import HeatFlow.WeakConvergence
public import HeatFlow.EllipticMeasureGeometry
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Regular
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Compactly supported smooth tests on a full-mass open subset determine weak
probability convergence in the complex plane. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace HeatFlow

/-- A compact set in an open planar set has a compactly supported smooth cutoff. -/
theorem exists_planeTestFunction_eq_one {K U : Set ℂ} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : PlaneTestFunction, tsupport (φ : ℂ → ℝ) ⊆ U ∧
      (∀ z, φ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ K, φ z = 1) := by
  obtain ⟨W, hWopen, hKW, hWcomp⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V, hVopen, hKV, hVU⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter hWopen).mem_nhdsSet.mpr (subset_inter hKU hKW))
  obtain ⟨f, hdiff, hrange, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hVopen hK.isClosed hKV
  have hcomp : HasCompactSupport f := by
    change IsCompact (tsupport f)
    rw [tsupport, hsupp]
    exact hWcomp.of_isClosed_subset isClosed_closure
      (hVU.trans inter_subset_right |>.trans subset_closure)
  let φ : PlaneTestFunction := ⟨f, hdiff, hcomp, subset_univ _⟩
  refine ⟨φ, ?_, ?_, ?_⟩
  · change tsupport f ⊆ U
    rw [tsupport, hsupp]
    exact hVU.trans inter_subset_left
  · intro z
    exact hrange (mem_range_self z)
  · intro z hz
    exact (hone z).mp hz

/-- Smooth tests supported inside a full-mass open set determine the weak topology.
The filter formulation applies in particular to positive-size and natural sequences. -/
theorem weakly_of_planeTest_integrals_on_open {ι : Type*} (l : Filter ι)
    [l.IsCountablyGenerated] [NeBot l]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (ν : ι → Measure ℂ)
    [∀ i, IsProbabilityMeasure (ν i)] (U : Set ℂ) (hU : IsOpen U) (hmass : μ Uᶜ = 0)
    (htest : ∀ φ : PlaneTestFunction, tsupport (φ : ℂ → ℝ) ⊆ U →
      Tendsto (fun i => ∫ z, φ z ∂ν i) l (𝓝 (∫ z, φ z ∂μ))) :
    Weakly l ν μ := by
  let μp : ProbabilityMeasure ℂ := ⟨μ, inferInstance⟩
  let νp : ι → ProbabilityMeasure ℂ := fun i => ⟨ν i, inferInstance⟩
  apply (weakly_iff_tendsto_probabilityMeasure l νp μp).mpr
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  change μ G ≤ l.liminf (fun i => ν i G)
  rw [← measure_inter_conull hmass]
  rw [(hG.inter hU).measurableSet.measure_eq_iSup_isCompact μ]
  apply iSup_le
  intro K
  apply iSup_le
  intro hKsub
  apply iSup_le
  intro hK
  obtain ⟨φ, hφsupp, hφrange, hφone⟩ :=
    exists_planeTestFunction_eq_one hK (hG.inter hU) hKsub
  have hμbound : μ K ≤ ENNReal.ofReal (∫ z, φ z ∂μ) := by
    apply (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).measure_le_integral
    · exact Filter.Eventually.of_forall (fun z => (hφrange z).1)
    · intro z hz
      exact (hφone z hz).ge
  have hνbound (i : ι) : ENNReal.ofReal (∫ z, φ z ∂ν i) ≤ ν i G := by
    apply integral_le_measure
    · intro z hz
      exact (hφrange z).2
    · intro z hz
      have hzero : φ z = 0 := by
        by_contra hn
        have ht : z ∈ tsupport (φ : ℂ → ℝ) := subset_tsupport _ hn
        exact hz (hφsupp ht).1
      exact hzero.le
  have hlim : Tendsto (fun i => ENNReal.ofReal (∫ z, φ z ∂ν i)) l
      (𝓝 (ENNReal.ofReal (∫ z, φ z ∂μ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (htest φ (hφsupp.trans inter_subset_right))
  apply hμbound.trans
  rw [← hlim.liminf_eq]
  exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hνbound)

/-- The uniform closed-disk law gives zero mass to the boundary circle. -/
theorem uniformClosedDisk_compl_ball :
    uniformClosedDisk (Metric.ball (0 : ℂ) 1)ᶜ = 0 := by
  have he : (Metric.ball (0 : ℂ) 1)ᶜ ∩ Metric.closedBall 0 1 = Metric.sphere 0 1 := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall,
      Metric.mem_sphere, not_lt]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  rw [uniformClosedDisk, smul_apply,
    Measure.restrict_apply measurableSet_ball.compl, he, Measure.addHaar_sphere volume]
  simp

/-- The actual strict ellipse law has full mass in its open interior. -/
theorem ellipticMeasure_compl_interior (S : ℝ) (c : ℂ) (hS : 0 < S) (hc : ‖c‖ < S) :
    ellipticMeasure S c (interior (ellipse S c))ᶜ = 0 := by
  let e := (ellipseCLM S c).toContinuousLinearEquivOfDetNeZero
    (ellipseCLM_det_pos S c hS hc).ne'
  have himage : e '' Metric.ball (0 : ℂ) 1 = interior (ellipse S c) := by
    have hh := e.toHomeomorph.image_interior (Metric.closedBall (0 : ℂ) 1)
    change e '' interior (Metric.closedBall (0 : ℂ) 1) =
      interior (e '' Metric.closedBall (0 : ℂ) 1) at hh
    rw [interior_closedBall (0 : ℂ) one_ne_zero] at hh
    exact hh.trans (congrArg interior (ellipse_eq_image_closedBall S c).symm)
  have hpre : ellipseCLM S c ⁻¹' interior (ellipse S c) = Metric.ball (0 : ℂ) 1 := by
    change e ⁻¹' interior (ellipse S c) = _
    rw [← himage]
    exact preimage_image_eq _ e.injective
  rw [← uniformClosedDisk_map_ellipseCLM S c hS hc,
    Measure.map_apply (ellipseCLM S c).continuous.measurable isOpen_interior.measurableSet.compl,
    preimage_compl, hpre, uniformClosedDisk_compl_ball]

/-- Interior smooth-test convergence suffices for the actual strict elliptic target law. -/
theorem weakly_ellipticMeasure_of_interior_planeTests {ι : Type*} (l : Filter ι)
    [l.IsCountablyGenerated] [NeBot l]
    (ν : ι → Measure ℂ) [∀ i, IsProbabilityMeasure (ν i)] (c : ℂ) (hc : ‖c‖ < 1)
    (htest : ∀ φ : PlaneTestFunction, tsupport (φ : ℂ → ℝ) ⊆ interior (ellipse 1 c) →
      Tendsto (fun i => ∫ z, φ z ∂ν i) l (𝓝 (∫ z, φ z ∂ellipticMeasure 1 c))) :
    Weakly l ν (ellipticMeasure 1 c) := by
  have := ellipticMeasure_probability 1 c zero_lt_one hc
  exact weakly_of_planeTest_integrals_on_open l (ellipticMeasure 1 c) ν
    (interior (ellipse 1 c)) isOpen_interior
    (ellipticMeasure_compl_interior 1 c zero_lt_one hc) htest

end HeatFlow
