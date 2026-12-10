module

public import HeatFlow.PolynomialLogPotential
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

import Mathlib.Tactic.Ring

/-! The actual distributional logarithmic root decomposition. The fundamental
solution identity for a single logarithmic pole is isolated as an explicit
analytic input; it is not asserted as a proved theorem here. -/

@[expose] public section
noncomputable section
open MeasureTheory Polynomial Real Set Filter TopologicalSpace
open scoped Topology Distributions ENNReal

namespace HeatFlow

abbrev PlaneDistribution := Distribution (⊤ : Opens ℂ) ℝ ⊤

/-- The canonical real Euclidean distributional Laplacian on the complex plane. -/
def planeDistributionLaplacian : PlaneDistribution →L[ℝ] PlaneDistribution :=
  LineDeriv.laplacianCLM ℝ ℂ PlaneDistribution

/-- The actual distribution induced by one locally integrable logarithmic pole. -/
def logPoleDistribution (w : ℂ) : PlaneDistribution :=
  Distribution.ofFun (⊤ : Opens ℂ) (fun z : ℂ => Real.log ‖z - w‖) volume ⊤

/-- The actual distribution induced by the normalized logarithmic polynomial. -/
def polynomialLogDistribution (N : Size) (p : Polynomial ℂ) : PlaneDistribution :=
  Distribution.ofFun (⊤ : Opens ℂ) (polynomialLogPotential N p) volume ⊤

/-- The empirical zero measure as a finite distribution, retaining root multiplicities. -/
def zeroMeasureDistribution (N : Size) (p : Polynomial ℂ) : PlaneDistribution :=
  ((N : ℕ) : ℝ)⁻¹ • (p.roots.map (fun w => (Distribution.delta w : PlaneDistribution))).sum

private theorem locallyIntegrable_multiset_sum {ι : Type*} (s : Multiset ι) (f : ι → ℂ → ℝ)
    (hf : ∀ a ∈ s, LocallyIntegrable (f a) volume) :
    LocallyIntegrable (fun z => (s.map (fun a => f a z)).sum) volume := by
  induction s using Multiset.induction_on with
  | empty => simpa using (locallyIntegrable_zero : LocallyIntegrable (fun _ : ℂ => (0 : ℝ)) volume)
  | cons a s ih =>
    have hfs : ∀ b ∈ s, LocallyIntegrable (f b) volume := fun b hb => hf b (by simp [hb])
    simp only [Multiset.map_cons, Multiset.sum_cons]
    change LocallyIntegrable (f a + fun z => (s.map (fun b => f b z)).sum) volume
    exact (hf a (by simp)).add (ih hfs)

private theorem distribution_ofFun_multiset_sum {ι : Type*} (s : Multiset ι) (f : ι → ℂ → ℝ)
    (hf : ∀ a ∈ s, LocallyIntegrable (f a) volume) :
    Distribution.ofFun (⊤ : Opens ℂ) (fun z => (s.map (fun a => f a z)).sum) volume ⊤ =
      (s.map (fun a => (Distribution.ofFun (⊤ : Opens ℂ) (f a) volume ⊤ : PlaneDistribution))).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero]
    change Distribution.ofFun (⊤ : Opens ℂ) (0 : ℂ → ℝ) volume ⊤ = 0
    exact Distribution.ofFun_zero
  | cons a s ih =>
    have hfs : ∀ b ∈ s, LocallyIntegrable (f b) volume := fun b hb => hf b (by simp [hb])
    simp only [Multiset.map_cons, Multiset.sum_cons]
    change Distribution.ofFun (⊤ : Opens ℂ) (f a + fun z => (s.map (fun b => f b z)).sum) volume ⊤ = _
    rw [Distribution.ofFun_add ((hf a (by simp)).locallyIntegrableOn _)
      ((locallyIntegrable_multiset_sum s f hfs).locallyIntegrableOn _), ih hfs]

/-- Exact distributional root decomposition, justified by actual local L1 and planar AE equality. -/
theorem polynomialLogDistribution_eq_root_sum (N : Size) {p : Polynomial ℂ} (hp : p.Monic) :
    polynomialLogDistribution N p = ((N : ℕ) : ℝ)⁻¹ •
      (p.roots.map logPoleDistribution).sum := by
  have he : polynomialLogPotential N p =ᵐ[volume]
      (((N : ℕ) : ℝ)⁻¹ • rootLogSum p) := polynomialLogPotential_eq_rootLogSum_ae N hp
  rw [polynomialLogDistribution, Distribution.ofFun_congr_ae (ae_restrict_of_ae he),
    Distribution.ofFun_smul]
  congr 1
  exact distribution_ofFun_multiset_sum p.roots (fun w z => Real.log ‖z - w‖)
    (fun w _ => locallyIntegrable_log_norm_sub_complex w)

/-- The actual normalized logarithm is classically harmonic at every nonroot. -/
theorem harmonicAt_polynomialLogPotential (N : Size) (p : Polynomial ℂ) (z : ℂ)
    (hz : p.eval z ≠ 0) : InnerProductSpace.HarmonicAt (polynomialLogPotential N p) z := by
  have hh := ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p) z (by trivial)).harmonicAt_log_norm hz
  exact hh.const_smul (c := (((N : ℕ) : ℝ)⁻¹))

/-- The proposition expressing the distributional fundamental-solution identity for a single logarithmic pole.
`HeatFlow.logPoleLaplacian_identity` proves it in `HeatFlow.LogKernelFundamental`. -/
def LogPoleLaplacianIdentity : Prop :=
  ∀ w : ℂ, planeDistributionLaplacian (logPoleDistribution w) =
    (2 * Real.pi) • (Distribution.delta w : PlaneDistribution)

/-- If the displayed scalar fundamental solution is supplied, linearity and
actual multiplicity-preserving factorization give Eq. (21) for every monic polynomial. -/
theorem polynomialLogDistribution_laplacian_of_logPole
    (hkernel : LogPoleLaplacianIdentity) (N : Size) {p : Polynomial ℂ} (hp : p.Monic) :
    planeDistributionLaplacian (polynomialLogDistribution N p) =
      (2 * Real.pi) • zeroMeasureDistribution N p := by
  rw [polynomialLogDistribution_eq_root_sum N hp, map_smul]
  have hs (s : Multiset ℂ) : planeDistributionLaplacian (s.map logPoleDistribution).sum =
      (2 * Real.pi) • (s.map (fun w => (Distribution.delta w : PlaneDistribution))).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih => simp only [Multiset.map_cons, Multiset.sum_cons, map_add, hkernel w, ih, smul_add]
  rw [hs, smul_smul, zeroMeasureDistribution, smul_smul, mul_comm]

private theorem integral_real_multiset_dirac (s : Multiset ℂ) (f : ℂ → ℝ) :
    Integrable f (s.map (fun w => Measure.dirac w)).sum ∧
      (∫ w, f w ∂(s.map (fun w => Measure.dirac w)).sum) = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨integrable_add_measure.mpr ⟨integrable_dirac (by simp), ih.1⟩, ?_⟩
    rw [integral_add_measure (integrable_dirac (by simp)) ih.1, integral_dirac, ih.2]

/-- The finite Dirac distribution is exactly the distribution of the empirical zero measure. -/
theorem zeroMeasureDistribution_eq_ofFun (N : Size) (p : Polynomial ℂ) :
    zeroMeasureDistribution N p = Distribution.ofFun (⊤ : Opens ℂ) (1 : ℂ → ℝ) (zeroMeasure N p) ⊤ := by
  have hN : ((N : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast N.pos.ne'
  have : IsFiniteMeasure (zeroMeasure N p) := ⟨by
    rw [zeroMeasure_univ]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN) (ENNReal.natCast_ne_top _))⟩
  ext φ
  have hs (s : Multiset ℂ) : (s.map (fun w => (Distribution.delta w : PlaneDistribution))).sum φ =
      (s.map (fun w => φ w)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih => simp [ih]
  rw [zeroMeasureDistribution, smul_apply, hs,
    Distribution.ofFun_apply (f := (1 : ℂ → ℝ))
      (locallyIntegrableOn_const (μ := zeroMeasure N p) (1 : ℝ))]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [zeroMeasure, integral_smul_measure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [(integral_real_multiset_dirac p.roots (fun w => φ w)).2]

/-- Normalized Eq. (21) under the scalar log-pole identity. -/
theorem polynomialLogDistribution_laplacian_eq_zeroMeasure_of_logPole
    (hkernel : LogPoleLaplacianIdentity) (N : Size) {p : Polynomial ℂ} (hp : p.Monic) :
    planeDistributionLaplacian (polynomialLogDistribution N p) =
      (2 * Real.pi) • Distribution.ofFun (⊤ : Opens ℂ) (1 : ℂ → ℝ) (zeroMeasure N p) ⊤ := by
  rw [polynomialLogDistribution_laplacian_of_logPole hkernel N hp, zeroMeasureDistribution_eq_ofFun]

abbrev PlaneTestFunction := TestFunction (⊤ : Opens ℂ) ℝ ⊤

/-- The same canonical Laplacian on compactly supported smooth test functions. -/
def planeTestLaplacian : PlaneTestFunction →L[ℝ] PlaneTestFunction :=
  LineDeriv.laplacianCLM ℝ ℂ PlaneTestFunction

/-- Distributional Laplacians act by the positive-sign Laplacian on test functions. -/
theorem planeDistributionLaplacian_apply (T : PlaneDistribution) (φ : PlaneTestFunction) :
    planeDistributionLaplacian T φ = T (planeTestLaplacian φ) := by
  simp only [planeDistributionLaplacian, planeTestLaplacian, LineDeriv.laplacianCLM,
    sum_apply, ContinuousLinearMap.comp_apply,
    LineDeriv.lineDerivOpCLM_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Distribution.lineDerivOp_apply_apply, map_neg, neg_neg]

/-- Exact weak-integral form of the single logarithmic-pole analytic obligation. -/
theorem logPoleLaplacianIdentity_iff_integral : LogPoleLaplacianIdentity ↔
    ∀ (w : ℂ) (φ : PlaneTestFunction),
      (∫ z : ℂ, (planeTestLaplacian φ) z * Real.log ‖z - w‖) = 2 * Real.pi * φ w := by
  have he (w : ℂ) (φ : PlaneTestFunction) :
      planeDistributionLaplacian (logPoleDistribution w) φ =
        ∫ z : ℂ, (planeTestLaplacian φ) z * Real.log ‖z - w‖ := by
    rw [planeDistributionLaplacian_apply, logPoleDistribution,
      Distribution.ofFun_apply ((locallyIntegrable_log_norm_sub_complex w).locallyIntegrableOn _)]
    rfl
  constructor
  · intro h w φ
    rw [← he, h w]
    simp [smul_apply, Distribution.delta_apply]
  · intro h w
    ext φ
    rw [he, h w φ]
    simp [smul_apply, Distribution.delta_apply]

end HeatFlow
