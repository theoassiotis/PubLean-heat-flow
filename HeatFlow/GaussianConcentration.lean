module

public import HeatFlow.GaussianSmoothConcentration
public import HeatFlow.GaussianSmoothApproximation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace HeatFlow

/-- Sharp Gaussian concentration for every globally Lipschitz real observable on the exact
finite-dimensional real Hilbert carriers of the concentration proposition. -/
theorem finiteGaussianLipschitzConcentration : FiniteGaussianLipschitzConcentration := by
  intro E _ _ _ _ _ L f hf
  exact hasSubgaussianMGF_stdGaussian_of_smooth_bound L f hf
    (fun g hgc hgl => hasSubgaussianMGF_stdGaussian_of_contDiff g hgc L hgl)

end HeatFlow
