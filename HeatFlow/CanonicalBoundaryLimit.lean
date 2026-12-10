module

public import HeatFlow.Corollary13
public import HeatFlow.GaussianMatrixHeatTransferGeneral
public import HeatFlow.MovingAffine
public import HeatFlow.SemicircleAdditionCanonical
public import HeatFlow.ZeroMeasureAffine

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace HeatFlow

/-- At zero deterministic matrix source, the actual variance-one boundary
heat-zero limit follows from the finite Hermite kernel for every initial
covariance, including the boundary and interior. -/
theorem ae_covarianceHeat_zero_source_boundary_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℂ) (X : RandomMatrixSequence Ω) (hX : ∀ N, EllipticGaussian P N 1 c (X N)) :
    ∀ᵐ ω ∂P, Weakly atTop (fun N => zeroMeasure N
      (covarianceHeat N c 1 (X N ω).charpoly)) ((semicircleMeasure 1).map Complex.ofReal) := by
  let α := complexArcsineMeasure 2
  let : IsProbabilityMeasure α := complexArcsineMeasure_probability 2 (by norm_num)
  have hU := continuous_logPotential_semicircle 1 zero_lt_one
  have hμ : ∀ᵐ x ∂semicircleMeasure 1, x ∈ Icc (-2 : ℝ) 2 := by
    have hs : ∀ᵐ x ∂semicircleMeasure 1, x ∈ (semicircleMeasure 1).support :=
      (semicircleMeasure 1).support_mem_ae
    simpa only [support_semicircleMeasure 1 zero_lt_one, Real.sqrt_one, mul_one] using hs
  have hcrit := weightedZeroConvergenceCriterion_complexArcsine 2 (by norm_num)
    (semicircleMeasure 1) hμ hU
  have htransfer (N : Size) (z : ℂ) :
      (∫ ω, ‖(heat N (c - 1) (X N ω).charpoly).eval z‖ ^ 2 ∂P) =
        Conditional.GUESecondMoment N z := by
    have h := (hX N).integral_covarianceHeat_charpoly_norm_sq_eq
      (finiteGUE_elliptic N 1 zero_le_one) (0 : Mat N) z
    simpa only [zero_add, covarianceHeat, Complex.ofReal_one, Conditional.GUESecondMoment] using h
  have hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᵐ z ∂α,
      (∫ ω, ‖(heat ⟨n + 1, Nat.succ_pos n⟩ (c - 1)
        ((0 : Mat ⟨n + 1, Nat.succ_pos n⟩) +
          X ⟨n + 1, Nat.succ_pos n⟩ ω).charpoly).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * logPotential (semicircleMeasure 1) z) ∂P) ≤
        Real.exp (ε * (n : ℝ)) := by
    intro ε hε
    have hN := OrderIso.pnatIsoNat.symm.tendsto_atTop.eventually
      (uniformGUEWeightedBound_semicircle_interval (ε / 2) (by positivity))
    have hmem : ∀ᵐ z ∂α, z ∈ arcsineInterval 2 :=
      mem_ae_iff.mpr (complexArcsineMeasure_compl_interval 2)
    filter_upwards [hN, eventually_ge_atTop 1] with n hn hn1
    filter_upwards [hmem] with z hz
    change (∫ ω, ‖(heat (Nat.succPNat n) (c - 1)
      ((0 : Mat (Nat.succPNat n)) + X (Nat.succPNat n) ω).charpoly).eval z‖ ^ 2 *
      Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * logPotential (semicircleMeasure 1) z) ∂P) ≤ _
    simp only [zero_add]
    rw [integral_mul_const, htransfer]
    calc
      _ ≤ Real.exp ((ε / 2) * ((n + 1 : ℕ) : ℝ)) := by
        simpa only [OrderIso.pnatIsoNat_symm_apply, Nat.succPNat_coe] using hn z hz
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        push_cast
        nlinarith
  have hae := ae_weakly_zeroMeasure_gaussian_heat_charpoly_of_pointwise_bound P α
    (isCompact_arcsineInterval 2) (complexArcsineMeasure_compl_interval 2)
    (logPotential (semicircleMeasure 1)) hU.continuousOn ((semicircleMeasure 1).map Complex.ofReal)
    hcrit (fun _ => 1) (fun _ => c) (fun _ => c - 1) (fun _ => 0)
    (fun n => X ⟨n + 1, Nat.succ_pos n⟩) (fun n => hX ⟨n + 1, Nat.succ_pos n⟩) hpoint
  filter_upwards [hae] with ω hω
  change Weakly atTop (fun n : ℕ => zeroMeasure (Nat.succPNat n)
    (heat (Nat.succPNat n) (c - 1)
      ((0 : Mat (Nat.succPNat n)) + X (Nat.succPNat n) ω).charpoly))
    ((semicircleMeasure 1).map Complex.ofReal) at hω
  exact Conditional.weakly_pnat_of_weakly_succ _ _
    (by simpa only [zero_add, covarianceHeat] using hω)

/-- The canonical Hermitian matrix empirical measures converge almost surely
under every coupling across sizes. -/
theorem ae_canonicalGUE_eigenvalueMeasure_weakly_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : RandomMatrixSequence Ω) (hX : ∀ N, EllipticGaussian P N 1 1 (X N)) :
    ∀ᵐ ω ∂P, Weakly atTop (fun N => eigenvalueMeasure N (X N ω))
      ((semicircleMeasure 1).map Complex.ofReal) := by
  simpa only [covarianceHeat, sub_self, heat_zero_time, eigenvalueMeasure] using
    ae_covarianceHeat_zero_source_boundary_one P 1 X hX

end HeatFlow
