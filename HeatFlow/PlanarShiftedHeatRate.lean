module

public import HeatFlow.EllipticSpectralWeakLimit
public import HeatFlow.PlanarShiftedNormRate
public import HeatFlow.GaussianPolynomialNormTransfer

@[expose] public section
noncomputable section

open MeasureTheory Filter Polynomial Metric Set TopologicalSpace
open scoped Topology

namespace HeatFlow

/-- Covariance transfer preserves the literal shifted polynomial norm at a common mean. -/
theorem planarShiftedPolynomialNormSq_covarianceHeat_eq (N : Size) (v : ℝ)
    (c₀ c₁ a : ℂ) (h₀ : ‖c₀‖ < v) (h₁ : ‖c₁‖ < v) (p : Polynomial ℂ) :
    planarShiftedPolynomialNormSq N v c₁ a (covarianceHeat N c₀ c₁ p) =
      planarShiftedPolynomialNormSq N v c₀ a p :=
  integral_ellipticScalarGaussian_translate_heat_norm_sq N v c₀ c₁ a h₀ h₁ p

/-- Equation (40) for the heat-evolved characteristic polynomial, simultaneously
for any prescribed countable family of interior shifts. -/
theorem ae_forall_tendsto_planarShiftedHeatNorm_log {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c₀ c₁ : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c₀ (A N))
    (v : ℝ) (h₀ : ‖c₀‖ < v) (h₁ : ‖c₁‖ < v) (hv : v < 1)
    (u : ι → ℂ) (hu : ∀ i, ‖u i‖ < 1) :
    ∀ᵐ ω ∂P, ∀ i, Tendsto (fun N : Size =>
      Real.log (planarShiftedPolynomialNormSq N v c₁ (((1 - v : ℝ) : ℂ) * u i)
        (covarianceHeat N c₀ c₁ (A N ω).charpoly)) / (N : ℝ))
      atTop (𝓝 (-1 + (1 - v) * ‖u i‖ ^ 2)) := by
  have hweak := ae_elliptic_eigenvalueMeasure_weakly A c₀ (h₀.trans hv) hA
  filter_upwards [ae_forall_tendsto_planarShiftedNorm_log P A c₀ hA hweak v h₀ hv u hu] with ω hω
  intro i
  simpa only [planarShiftedPolynomialNormSq_covarianceHeat_eq _ v c₀ c₁ _ h₀ h₁,
    planarShiftedCharpolyNormSq] using hω i

private theorem ellipseCLM_one_eq_planarEllipseMap (c u : ℂ) :
    ellipseCLM 1 c u = planarEllipseMap c u := by
  simp [planarEllipseMap]

/-- The image of an interior disk point under a strict planar elliptic map is interior. -/
theorem planarEllipseMap_mem_interior (c u : ℂ) (hc : ‖c‖ < 1) (hu : ‖u‖ < 1) :
    planarEllipseMap c u ∈ interior (ellipse 1 c) := by
  let e := (ellipseCLM 1 c).toContinuousLinearEquivOfDetNeZero
    (ellipseCLM_det_pos 1 c zero_lt_one hc).ne'
  have he : e '' ball (0 : ℂ) 1 = interior (ellipse 1 c) := by
    have hh := e.toHomeomorph.image_interior (closedBall (0 : ℂ) 1)
    change e '' interior (closedBall (0 : ℂ) 1) =
      interior (e '' closedBall (0 : ℂ) 1) at hh
    rw [interior_closedBall (0 : ℂ) one_ne_zero] at hh
    exact hh.trans (congrArg interior (ellipse_eq_image_closedBall 1 c).symm)
  rw [← he]
  exact ⟨u, by simpa only [mem_ball, dist_zero_right] using hu, ellipseCLM_one_eq_planarEllipseMap c u⟩

/-- One countable family of interior disk points has a dense image in every closed ellipse. -/
theorem exists_planarEllipseMap_dense_shifts :
    ∃ u : ℕ → ℂ, (∀ n, ‖u n‖ < 1) ∧
      ∀ c : ℂ, ellipse 1 c ⊆ closure (range (fun n => planarEllipseMap c (u n))) := by
  let B := ball (0 : ℂ) 1
  let _ : Nonempty B := ⟨⟨0, by simp [B]⟩⟩
  let u₀ := TopologicalSpace.denseSeq B
  let u (n : ℕ) : ℂ := u₀ n
  have hu (n : ℕ) : ‖u n‖ < 1 := by
    have hn : (u₀ n : ℂ) ∈ ball (0 : ℂ) 1 := (u₀ n).property
    simpa only [u, mem_ball, dist_zero_right] using hn
  have hB : B ⊆ closure (range u) := by
    have hd : Dense (range u₀) := TopologicalSpace.denseRange_denseSeq B
    have hh := Subtype.dense_iff.mp hd
    rw [← range_comp] at hh
    exact hh
  have hclosed : closedBall (0 : ℂ) 1 ⊆ closure (range u) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact closure_minimal hB isClosed_closure
  refine ⟨u, hu, fun c => ?_⟩
  rw [ellipse_eq_image_closedBall]
  have hh : ellipseCLM 1 c '' closedBall (0 : ℂ) 1 ⊆
      closure (ellipseCLM 1 c '' range u) :=
    (image_mono hclosed).trans (image_closure_subset_closure_image (ellipseCLM 1 c).continuous)
  simpa only [← range_comp, Function.comp_def, ellipseCLM_one_eq_planarEllipseMap] using hh

end HeatFlow
