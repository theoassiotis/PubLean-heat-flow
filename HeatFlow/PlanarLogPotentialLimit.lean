module

public import HeatFlow.PlanarDiskLocalL1
public import HeatFlow.PlanarUniformDiskContact
public import HeatFlow.PlanarShiftedNormContact
public import HeatFlow.PlanarShiftedHeatRate
public import HeatFlow.PlanarHeatGlobalGrowthAE

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Metric Polynomial
open scoped Topology

namespace HeatFlow

/-- The contact and smoothing form of the potential identification in §4.3,
for actual monic polynomial logarithmic potentials and centred shifted norms. -/
theorem tendsto_planarLogPotential_localL1_of_shifted_rates
    (v : ℝ) (c : ℂ) (hc : ‖c‖ < v) (hv : v < 1)
    (q : Size → Polynomial ℂ) (hq : ∀ N, (q N).Monic)
    (hdegree : ∀ N, (q N).natDegree = (N : ℕ)) (u : ℕ → ℂ)
    (hdense : ellipse 1 c ⊆ closure (range (fun j => planarEllipseMap c (u j))))
    (hrate : ∀ j, Tendsto (fun N : Size =>
      Real.log (planarShiftedPolynomialNormSq N v c (((1 - v : ℝ) : ℂ) * u j) (q N)) / (N : ℝ))
      atTop (𝓝 (-1 + (1-v) * ‖u j‖ ^ 2)))
    (hupper : ∀ ε > 0, ∀ᶠ N : Size in atTop, ∀ z, (q N).eval z ≠ 0 →
      polynomialLogPotential N (q N) z ≤ planarEllipseQuadraticPotential c z + ε)
    {K : Set ℂ} (hK : IsCompact K) (hKi : K ⊆ interior (ellipse 1 c)) :
    Tendsto (fun N : Size => ∫ z in K,
      |polynomialLogPotential N (q N) z - planarEllipseQuadraticPotential c z|) atTop (𝓝 0) := by
  let D := range (fun j => planarEllipseMap c (u j))
  let V := planarEllipseQuadraticPotential c
  have hV : Continuous V :=
    ((continuous_ellipticScalarQuadratic 1 c 0).div_const 2).sub continuous_const
  have hcontact (b : ℂ) (hb : b ∈ D) (r η : ℝ) (hr : 0 < r) (hη : 0 < η) :
      ∀ᶠ N : Size in atTop, ∃ z ∈ ball b r, (q N).eval z ≠ 0 ∧
        V z - η < polynomialLogPotential N (q N) z := by
    obtain ⟨j, rfl⟩ := hb
    exact eventually_near_contact_of_shifted_norm_rate v c (u j) hc hv q hq (hrate j) hupper r η hr hη
  refine tendsto_integral_abs_sub_of_diskAverage_lower atTop (U := interior (ellipse 1 c))
    isOpen_interior (f := fun N => polynomialLogPotential N (q N)) ?_
    (fun N => locallyIntegrable_polynomialLogPotential N (hq N)) hV ?_ ?_ hK hKi
  · intro N
    change Measurable (fun z : ℂ => ((N : ℕ) : ℝ)⁻¹ * Real.log ‖(q N).eval z‖)
    exact measurable_const.mul (Real.measurable_log.comp (q N).continuous.norm.measurable)
  · intro ε hε
    filter_upwards [hupper ε hε] with N hN
    exact (ae_eval_ne_zero (q N) (hq N).ne_zero).mono hN
  · intro R hR L hL hLi ε hε
    exact eventually_uniform_polynomial_diskAverage_lower D L hL
      (hLi.trans (interior_subset.trans hdense)) V hV q hq hdegree hcontact R hR ε hε

/-- The heat-transformed logarithmic potentials converge locally in L¹
throughout the ellipse interior on one event of full probability. -/
theorem ae_planarHeat_logPotential_localL1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c₀ c₁ : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c₀ (A N)) (hc₀ : ‖c₀‖ < 1) (hc₁ : ‖c₁‖ < 1) :
    ∀ᵐ ω ∂P, ∀ K : Set ℂ, IsCompact K → K ⊆ interior (ellipse 1 c₁) →
      Tendsto (fun N : Size => ∫ z in K,
        |polynomialLogPotential N (covarianceHeat N c₀ c₁ (A N ω).charpoly) z -
            planarEllipseQuadraticPotential c₁ z|) atTop (𝓝 0) := by
  obtain ⟨v, hv0, hv⟩ := exists_between (max_lt hc₀ hc₁)
  have h₀ : ‖c₀‖ < v := (le_max_left _ _).trans_lt hv0
  have h₁ : ‖c₁‖ < v := (le_max_right _ _).trans_lt hv0
  obtain ⟨u, hu, hdense⟩ := exists_planarEllipseMap_dense_shifts
  filter_upwards [ae_forall_tendsto_planarShiftedHeatNorm_log P A c₀ c₁ hA v h₀ h₁ hv u hu,
    ae_planarHeat_global_logPotential_upper P A c₀ c₁ hA hc₀ hc₁] with ω hrate hupper
  intro K hK hKi
  let q (N : Size) := covarianceHeat N c₀ c₁ (A N ω).charpoly
  have hq (N : Size) : (q N).Monic :=
    monic_heat N (c₀-c₁) (Matrix.charpoly_monic (A N ω))
  have hd (N : Size) : (q N).natDegree = (N : ℕ) := by
    simp only [q, covarianceHeat, natDegree_heat, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  exact tendsto_planarLogPotential_localL1_of_shifted_rates v c₁ h₁ hv q hq hd u
    (hdense c₁) hrate hupper hK hKi

end HeatFlow
