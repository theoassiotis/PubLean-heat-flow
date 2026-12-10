module

public import HeatFlow.PlanarShiftedNormAsymptoticLower
public import HeatFlow.PlanarShiftedNormUpperBound

import Mathlib.Tactic.Linarith

/-! Exact shifted Gaussian norm rates from the actual initial eigenvalue law.
The initial weak law is an explicit input; the finite Gaussian marginal bounds and
all shifted-norm integrability are proved in the imported modules. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped Topology

namespace HeatFlow

/-- Deterministic lower rate as a literal extended-real liminf. -/
theorem planarShiftedPolynomialNormSq_liminf_ge
    (p : Size → Polynomial ℂ) (hp : ∀ N, (p N).Monic)
    (hdegree : ∀ N, (p N).natDegree = (N : ℕ))
    (c : ℂ) (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1)
    (hw : Weakly atTop (fun N => zeroMeasure N (p N)) (ellipticMeasure 1 c))
    (u : ℂ) (hu : ‖u‖ < 1) :
    ((-1 + (1-v) * ‖u‖ ^ 2 : ℝ) : EReal) ≤
      Filter.liminf (fun N : Size =>
        ((Real.log (planarShiftedPolynomialNormSq N v c (((1-v : ℝ) : ℂ) * u) (p N)) /
          (N : ℝ) : ℝ) : EReal)) atTop := by
  apply EReal.le_of_forall_ratCast_lt_imp_le
  intro b hb
  have hb' : (b : ℝ) < -1 + (1-v) * ‖u‖ ^ 2 := EReal.coe_lt_coe_iff.mp hb
  apply Filter.le_liminf_of_le (by isBoundedDefault)
  filter_upwards [eventually_planarShiftedPolynomialNormSq_log_lower p hp hdegree c v hc hv hw
    u hu ((-1 + (1-v) * ‖u‖ ^ 2) - b) (sub_pos.mpr hb')] with N hN
  apply EReal.coe_le_coe_iff.mpr
  simpa only [sub_sub_cancel, div_eq_mul_inv] using hN

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Actual characteristic-polynomial shifted norm convergence for each interior shift.
The sole asymptotic input is the almost-sure initial empirical elliptic law. -/
theorem ae_tendsto_planarShiftedNorm_log
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c (A N))
    (hweak : ∀ᵐ ω ∂P, Weakly atTop (fun N => zeroMeasure N (A N ω).charpoly)
      (ellipticMeasure 1 c))
    (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1) (u : ℂ) (hu : ‖u‖ < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun N : Size =>
      Real.log (planarShiftedCharpolyNormSq N v c u (A N ω)) / (N : ℝ))
      atTop (𝓝 (-1 + (1-v) * ‖u‖ ^ 2)) := by
  filter_upwards [hweak, ae_planarShiftedNorm_log_upper P A c hA v hc hv u] with ω hw hupper
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hlower := eventually_planarShiftedPolynomialNormSq_log_lower
      (fun N => (A N ω).charpoly) (fun N => Matrix.charpoly_monic _)
      (fun N => by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
      c v hc hv hw u hu (((-1 + (1-v) * ‖u‖ ^ 2) - r) / 2) (by linarith)
    filter_upwards [hlower] with N hN
    change r < Real.log (planarShiftedPolynomialNormSq N v c (((1-v : ℝ) : ℂ)*u)
      (A N ω).charpoly) / (N : ℝ)
    linarith
  · intro r hr
    filter_upwards [hupper ((r - (-1 + (1-v) * ‖u‖ ^ 2)) / 2) (by linarith)] with N hN
    linarith

/-- One common full-measure event gives the exact rate for any countable interior family. -/
theorem ae_forall_tendsto_planarShiftedNorm_log {ι : Type*} [Countable ι]
    (P : Measure Ω) (A : RandomMatrixSequence Ω) (c : ℂ)
    (hA : ∀ N, EllipticGaussian P N 1 c (A N))
    (hweak : ∀ᵐ ω ∂P, Weakly atTop (fun N => zeroMeasure N (A N ω).charpoly)
      (ellipticMeasure 1 c))
    (v : ℝ) (hc : ‖c‖ < v) (hv : v < 1) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ < 1) :
    ∀ᵐ ω ∂P, ∀ i, Tendsto (fun N : Size =>
      Real.log (planarShiftedCharpolyNormSq N v c (u i) (A N ω)) / (N : ℝ))
      atTop (𝓝 (-1 + (1-v) * ‖u i‖ ^ 2)) :=
  ae_all_iff.mpr (fun i => ae_tendsto_planarShiftedNorm_log P A c hA hweak v hc hv (u i) (hu i))

end HeatFlow
