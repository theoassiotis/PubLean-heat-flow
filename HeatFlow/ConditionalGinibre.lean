module

public import HeatFlow.HeatCharpolyMeasurable
public import HeatFlow.Ginibre
public import HeatFlow.GUEAdapter
public import HeatFlow.Statements
public import Mathlib.Order.Filter.AtTopBot.Map

/-!
Conditional reduction of the Exact Corollary 1.3 target from
arXiv:2608.05185v2. Three substantive inputs remain explicit:
(1) Ginibre-to-GUE second-moment transfer,
(2) the uniform weighted finite-GUE bound, and
(3) the deterministic weighted zero-convergence criterion.

The reduction takes the moment-transfer, target-moment and weighted extremality inputs as hypotheses. The finite analytic integrability
requirements are discharged from the checked Gaussian/Ginibre laws. Different
matrix sizes may be coupled arbitrarily. The canonical GUE expectation uses
its own size-dependent OV probability space, not an assumed coupling.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace HeatFlow.Conditional

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual finite-GUE characteristic-polynomial second moment, in the
paper's variance-one normalization. Its canonical sample space depends on `N`. -/
def GUESecondMoment (N : Size) (z : ℂ) : ℝ :=
  ∫ H : OV.MatrixModel.Hermitian (N : ℕ),
    ‖(finiteGUE N 1 H).charpoly.eval z‖ ^ 2
      ∂OV.MatrixModel.gaussianHermitianLaw (N : ℕ)

/-- The moment-transfer hypothesis for the fixed source family.
Only marginal expectations occur, so no across-size coupling is assumed. -/
def GinibreHeatSecondMomentTransfer (P : Measure Ω) (G : RandomMatrixSequence Ω) : Prop :=
  ∀ N, Ginibre P N (G N) → ∀ z : ℂ,
    (∫ ω, ‖(heat N (-1) (G N ω).charpoly).eval z‖ ^ 2 ∂P) = GUESecondMoment N z

/-- The uniform weighted marginal hypothesis on the chosen
compact integration set. The size index is the paper's positive integer `N`. -/
def UniformGUEWeightedBound (K : Set ℂ) (U : ℂ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : Size in atTop, ∀ z ∈ K,
    GUESecondMoment N z * Real.exp (-2 * ((N : ℕ) : ℝ) * U z) ≤
      Real.exp (ε * ((N : ℕ) : ℝ))

/-- The canonical GUE expectation is a genuine integrable second moment.
This finite-dimensional fact does not establish any asymptotic bound. -/
theorem integrable_GUE_charpoly_norm_sq (N : Size) (z : ℂ) :
    Integrable (fun H : OV.MatrixModel.Hermitian (N : ℕ) =>
      ‖(finiteGUE N 1 H).charpoly.eval z‖ ^ 2)
      (OV.MatrixModel.gaussianHermitianLaw (N : ℕ)) := by
  have hG := finiteGUE_elliptic N 1 (by norm_num)
  have heq (H : OV.MatrixModel.Hermitian (N : ℕ)) := Polynomial.eval_eq_sum_range'
    (show (finiteGUE N 1 H).charpoly.natDegree < (N : ℕ) + 1 by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact Nat.lt_succ_self _) z
  have hm : MemLp (fun H : OV.MatrixModel.Hermitian (N : ℕ) =>
      (finiteGUE N 1 H).charpoly.eval z) 2 (OV.MatrixModel.gaussianHermitianLaw (N : ℕ)) := by
    simp_rw [heq]
    apply memLp_finsetSum
    intro k _
    have hc := hG.allFiniteLp_charpoly_coeff (0 : Mat N) k 2 (by norm_num)
    simp only [zero_add] at hc
    exact hc.mul_const (z ^ k)
  exact hm.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)


/-- The source side of the conditional moment-transfer identity is also a genuine integrable
second moment at every spatial point, supplied by the Ginibre Gaussian law. -/
theorem integrable_Ginibre_heat_charpoly_norm_sq
    {P : Measure Ω} {N : Size} {G : Ω → Mat N} (hG : Ginibre P N G) (z : ℂ) :
    Integrable (fun ω => ‖(heat N (-1) (G ω).charpoly).eval z‖ ^ 2) P := by
  have hdegree (ω : Ω) : (heat N (-1) (G ω).charpoly).natDegree < (N : ℕ) + 1 :=
    (natDegree_heat N (-1) _).trans_lt (by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact Nat.lt_succ_self _)
  have heq (ω : Ω) := Polynomial.eval_eq_sum_range' (hdegree ω) z
  have hm : MemLp (fun ω => (heat N (-1) (G ω).charpoly).eval z) 2 P := by
    simp_rw [heq]
    apply memLp_finsetSum
    intro k _
    have hc := hG.toEllipticGaussian.allFiniteLp_heat_charpoly_coeff (0 : Mat N) (-1) k 2
      (by norm_num)
    simp only [zero_add] at hc
    exact hc.mul_const (z ^ k)
  exact hm.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)

theorem GUESecondMoment_nonneg (N : Size) (z : ℂ) : 0 ≤ GUESecondMoment N z := by
  apply integral_nonneg
  intro H
  positivity

/-- The conditional framework's product-integrability premise is discharged for
actual Ginibre heat-characteristic polynomials by their Gaussian entry moments. -/
theorem ginibre_heat_weighted_product_integrable
    (P : Measure Ω) (G : RandomMatrixSequence Ω) (hG : ∀ N, Ginibre P N (G N))
    (α : Measure ℂ) [IsFiniteMeasure α] {K : Set ℂ} (hK : IsCompact K)
    (hsupport : α Kᶜ = 0) (U : ℂ → ℝ) (hU : ContinuousOn U K) :
    WeightedPolynomialProductIntegrable P α U
      (fun n ω => heat (Nat.succPNat n) (-1)
        (G (Nat.succPNat n) ω).charpoly) := by
  intro n
  have hint :=
    (hG (Nat.succPNat n)).toEllipticGaussian.integrable_weighted_heat_charpoly_prod
      (0 : Mat (Nat.succPNat n)) (-1) α hK hsupport U hU
  convert hint using 1
  funext x
  simp only [zero_add, Nat.succPNat_coe, Nat.succ_eq_add_one]
  rfl

/-- Integrate the transfer and target-moment estimates into the expected-norm bound.
 The shift from `N` to `n + 1` uses rate `ε/2` and eventual `n ≥ 1`. -/
theorem eventually_ginibre_expected_weighted_integrand_le
    (P : Measure Ω) (G : RandomMatrixSequence Ω) (hG : ∀ N, Ginibre P N (G N))
    (α : Measure ℂ) {K : Set ℂ} (hsupport : α Kᶜ = 0) (U : ℂ → ℝ)
    (htransfer : GinibreHeatSecondMomentTransfer P G)
    (hbound : UniformGUEWeightedBound K U) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᵐ z ∂α,
      (∫ ω, ‖(heat (Nat.succPNat n) (-1)
          (G (Nat.succPNat n) ω).charpoly).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂P) ≤ Real.exp (ε * (n : ℝ)) := by
  intro ε hε
  have hN := OrderIso.pnatIsoNat.symm.tendsto_atTop.eventually (hbound (ε / 2) (by positivity))
  have hmem : ∀ᵐ z ∂α, z ∈ K := by
    rw [ae_iff]
    exact hsupport
  filter_upwards [hN, eventually_ge_atTop 1] with n hn hn1
  filter_upwards [hmem] with z hz
  rw [integral_mul_const]
  rw [htransfer (Nat.succPNat n) (hG (Nat.succPNat n)) z]
  calc
    GUESecondMoment (Nat.succPNat n) z *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z)
      ≤ Real.exp ((ε / 2) * ((n + 1 : ℕ) : ℝ)) := by simpa only [OrderIso.pnatIsoNat_symm_apply, Nat.succPNat_coe] using hn z hz
    _ ≤ Real.exp (ε * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      push_cast
      nlinarith

/-- Reindexing positive sizes by `n + 1` preserves the paper's weak convergence. -/
theorem weakly_pnat_of_weakly_succ (ν : Size → Measure ℂ) (μ : Measure ℂ)
    (h : Weakly atTop (fun n : ℕ => ν (Nat.succPNat n)) μ) :
    Weakly atTop ν μ := by
  intro f
  have hf : Tendsto (fun n : ℕ => ∫ z, f z ∂ν (Nat.succPNat n))
      atTop (𝓝 (∫ z, f z ∂μ)) := h f
  have hout := hf.comp OrderIso.pnatIsoNat.tendsto_atTop
  change Tendsto (fun N : Size => ∫ z, f z ∂ν (Nat.succPNat N.natPred))
    atTop (𝓝 (∫ z, f z ∂μ)) at hout
  simpa only [PNat.succPNat_natPred] using hout

/-- Exact Corollary 1.3 target, conditional on three named mathematical
inputs for moment transfer, the target moment estimate and weighted extremality. This theorem does not prove those inputs or claim unconditional
completion of the corollary. All finite analytic integrability assumptions have
been discharged from the Ginibre contract. -/
theorem corollary13_of_three_inputs
    (P : Measure Ω) [IsProbabilityMeasure P] (G : RandomMatrixSequence Ω)
    (α : Measure ℂ) [IsProbabilityMeasure α] {K : Set ℂ} (hK : IsCompact K)
    (hsupport : α Kᶜ = 0) (U : ℂ → ℝ) (hU : ContinuousOn U K)
    (htransfer : GinibreHeatSecondMomentTransfer P G)
    (hbound : UniformGUEWeightedBound K U)
    (hcriterion : WeightedZeroConvergenceCriterion α U
      ((semicircleMeasure 1).map Complex.ofReal)) :
    Draft.corollary13Target P G := by
  intro hG
  have hpoly : ∀ n : ℕ, ∀ᵐ ω ∂P,
      (heat (Nat.succPNat n) (-1)
        (G (Nat.succPNat n) ω).charpoly).Monic ∧
      (heat (Nat.succPNat n) (-1)
        (G (Nat.succPNat n) ω).charpoly).natDegree = n + 1 := by
    intro n
    apply ae_of_all
    intro ω
    refine ⟨monic_heat _ _ (Matrix.charpoly_monic _), ?_⟩
    exact (natDegree_heat _ _ _).trans (by
      simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      rfl)
  have hae := ae_weakly_zeroMeasure_of_pointwise_weighted_integral_bound
    P α U ((semicircleMeasure 1).map Complex.ofReal) hcriterion
    (fun n ω => heat (Nat.succPNat n) (-1)
      (G (Nat.succPNat n) ω).charpoly) hpoly
    (ginibre_heat_weighted_product_integrable P G hG α hK hsupport U hU)
    (eventually_ginibre_expected_weighted_integrand_le P G hG α hsupport U htransfer hbound)
  filter_upwards [hae] with ω hω
  exact weakly_pnat_of_weakly_succ _ _ hω

end HeatFlow.Conditional
