module

public import HeatFlow.EllipticMeanWeakLimit
public import HeatFlow.EllipticMatrixConcentration
public import HeatFlow.CountableWeakTests
public import HeatFlow.ZeroMeasure

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace HeatFlow

/-- Lemma 3.3. The weak convergence holds on one event of probability one for
any coupling of the strict elliptic Gaussian marginals across sizes. -/
theorem ae_elliptic_eigenvalueMeasure_weakly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (X : RandomMatrixSequence Ω) (c : ℂ) (hc : ‖c‖ < 1)
    (hX : ∀ N : Size, EllipticGaussian P N 1 c (X N)) :
    ∀ᵐ ω ∂P, Weakly atTop (fun N => eigenvalueMeasure N (X N ω)) (ellipticMeasure 1 c) := by
  apply ae_weakly_of_ae_tendsto_integral P atTop
    (fun ω N => eigenvalueMeasure N (X N ω)) (ellipticMeasure 1 c)
    (fun ω N => isProbabilityMeasure_eigenvalueMeasure N (X N ω))
    (ellipticMeasure_probability 1 c zero_lt_one hc)
  intro f
  have hmean := weakly_ellipticMeanSpectrumMeasure c hc f
  filter_upwards [EllipticGaussian.ae_tendsto_boundedContinuous_test_sub_mean X
    (fun _ => c) hX (fun _ => hc) f] with ω hω
  simpa only [sub_add_cancel, zero_add] using hω.add hmean

end HeatFlow
