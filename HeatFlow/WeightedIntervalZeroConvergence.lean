module

public import HeatFlow.CompactExteriorLogTests
public import HeatFlow.WeakProjectionTransfer
public import HeatFlow.WeightedIntervalPoissonTests
public import HeatFlow.ConditionalZeroConvergence

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace HeatFlow

/-- Given the exterior logarithmic convergence of the projected roots,
the actual complex roots converge weakly under the interval weighted bound. -/
theorem weakly_zeroMeasure_of_weightedNormSq_of_projected_exterior_tests
    (R : ℝ) (hR : 0 < R) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (hU : Continuous (logPotential μ))
    (p : ℕ → Polynomial ℂ) (hm : ∀ n, (p n).Monic)
    (hd : ∀ n, (p n).natDegree = n + 1)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      weightedPolynomialNormSq (complexArcsineMeasure R) (logPotential μ) (n + 1) (p n) ≤
        Real.exp (ε * (n : ℝ)))
    (hext : ∀ z > R, Tendsto
      (fun n => ∫ x : ℝ, Real.log (z - x) ∂intervalProjectedZeroMeasure R
        ⟨n + 1, Nat.succ_pos n⟩ (p n)) atTop (𝓝 (∫ x, Real.log (z - x) ∂μ))) :
    Weakly atTop (fun n => zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (p n))
      (μ.map Complex.ofReal) := by
  let ν (n : ℕ) := zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (p n)
  let ρ (n : ℕ) := intervalProjectedZeroMeasure R ⟨n + 1, Nat.succ_pos n⟩ (p n)
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n =>
    isProbabilityMeasure_zeroMeasure ⟨n + 1, Nat.succ_pos n⟩ (p n) (hd n)
  let : ∀ n, IsProbabilityMeasure (ρ n) := fun n =>
    isProbabilityMeasure_intervalProjectedZeroMeasure R ⟨n + 1, Nat.succ_pos n⟩ (p n) (hd n)
  have hw : Weakly atTop ρ μ :=
    weakly_of_exterior_log_tests hμ
      (fun n => intervalProjectedZeroMeasure_ae_mem R hR ⟨n + 1, Nat.succ_pos n⟩ (p n)) hext
  let q : ℂ → ℂ := fun z => (intervalRootProjection R z : ℂ)
  have hq : Continuous q := Complex.continuous_ofReal.comp (continuous_intervalRootProjection R)
  have hqK (z : ℂ) : q z ∈ arcsineInterval R :=
    ⟨intervalRootProjection R z, intervalRootProjection_mem R hR z, rfl⟩
  have hmaps (n : ℕ) : (ρ n).map Complex.ofReal = (ν n).map q := by
    change ((ν n).map (intervalRootProjection R)).map Complex.ofReal = _
    rw [Measure.map_map Complex.measurable_ofReal
      (continuous_intervalRootProjection R).measurable]
    rfl
  have hw' : Weakly atTop (fun n => (ν n).map q) (μ.map Complex.ofReal) := by
    simpa only [hmaps] using hw.map Complex.continuous_ofReal
  apply weakly_of_map_of_vanishing_displacement (isCompact_arcsineInterval R) hq hqK _ hw'
  intro δ hδ
  have he (z : ℂ) : dist z (q z) = Metric.infDist z (arcsineInterval R) :=
    dist_intervalRootProjection_eq_infDist R hR z
  simp_rw [he]
  exact tendsto_zeroMeasure_off_arcsineInterval_of_weightedNormSq R hR μ hμ hU p hm hd hb δ hδ

/-- The exact deterministic criterion of Lemma 6.1 for actual interval arcsine
measure and the continuous logarithmic potential of a real probability.
The polynomial coefficients and zeros may be complex. -/
theorem weightedZeroConvergenceCriterion_complexArcsine
    (R : ℝ) (hR : 0 < R) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (hU : Continuous (logPotential μ)) :
    WeightedZeroConvergenceCriterion (complexArcsineMeasure R) (logPotential μ)
      (μ.map Complex.ofReal) := by
  intro p hm hd hb
  exact weakly_zeroMeasure_of_weightedNormSq_of_projected_exterior_tests
    R hR μ hμ hU p hm hd hb
    (tendsto_integral_rightExterior_log_intervalProjectedZeroMeasure R hR μ hμ hU p hm hd hb)

end HeatFlow
