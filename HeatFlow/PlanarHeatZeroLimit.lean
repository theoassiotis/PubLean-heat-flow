module

public import HeatFlow.PlanarLogPotentialLimit
public import HeatFlow.PlanarLocalL1ZeroLimit

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace HeatFlow

/-- Proposition 4.1 for arbitrary couplings of the strict variance-one
Gaussian marginals. The empirical measures retain every root multiplicity. -/
theorem ae_planar_covarianceHeat_zeroMeasure_weakly {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c₀ c₁ : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c₀ (A N)) (hc₀ : ‖c₀‖ < 1) (hc₁ : ‖c₁‖ < 1) :
    ∀ᵐ ω ∂P, Weakly atTop (fun N =>
      zeroMeasure N (covarianceHeat N c₀ c₁ (A N ω).charpoly)) (ellipticMeasure 1 c₁) := by
  filter_upwards [ae_planarHeat_logPotential_localL1 P A c₀ c₁ hA hc₀ hc₁] with ω hω
  let p N := covarianceHeat N c₀ c₁ (A N ω).charpoly
  have hm (N : Size) : (p N).Monic := monic_heat N (c₀-c₁) (Matrix.charpoly_monic (A N ω))
  have hd (N : Size) : (p N).natDegree = (N : ℕ) := by
    simp only [p, covarianceHeat, natDegree_heat, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  exact weakly_zeroMeasure_elliptic_of_localL1 p hm hd c₁ hc₁ hω

end HeatFlow
