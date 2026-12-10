module

public import HeatFlow.HermitianZeroMoments
public import HeatFlow.WeakEmbedding
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace HeatFlow

/-- Weak probability limits retain concentration on a fixed closed set. -/
theorem Weakly.measure_compl_eq_zero_of_isClosed {ι X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter ι} [l.NeBot]
    {μ : ι → Measure X} {ν : Measure X} (hw : Weakly l μ ν)
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (hν : IsProbabilityMeasure ν)
    {K : Set X} (hK : IsClosed K) (hc : ∀ i, μ i Kᶜ = 0) : ν Kᶜ = 0 := by
  let ps : ι → ProbabilityMeasure X := fun i => ⟨μ i, hμ i⟩
  let p : ProbabilityMeasure X := ⟨ν, hν⟩
  have ht : Tendsto ps l (𝓝 p) :=
    (weakly_iff_tendsto_probabilityMeasure l ps p).mp hw
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hK.isOpen_compl
  change ν Kᶜ ≤ l.liminf (fun i => μ i Kᶜ) at hl
  simp only [hc, liminf_const] at hl
  exact le_antisymm hl bot_le

/-- Hermitian eigenvalues are bounded by the Euclidean operator norm. -/
theorem abs_eigenvalue_le_operatorNorm (N : Size) (A : Mat N) (hA : A.IsHermitian)
    (i : Fin (N : ℕ)) : |hA.eigenvalues i| ≤ operatorNorm N A := by
  let T := Matrix.toEuclideanCLM (n := Fin (N : ℕ)) (𝕜 := ℂ) A
  let v := hA.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have he : T v = (hA.eigenvalues i) • v := by
    apply WithLp.ofLp_injective
    exact hA.mulVec_eigenvectorBasis i
  have hn := T.le_opNorm v
  rw [he, norm_smul, hv, mul_one, mul_one] at hn
  exact hn

/-- The finite Hermitian empirical law is concentrated on its uniform real interval. -/
theorem eigenvalueMeasure_compl_realInterval (N : Size) (A : Mat N) (hA : A.IsHermitian)
    (M : ℝ) (hM : operatorNorm N A ≤ M) :
    eigenvalueMeasure N A (Complex.ofReal '' Icc (-M) M)ᶜ = 0 := by
  classical
  have hK : IsCompact (Complex.ofReal '' Icc (-M) M) :=
    isCompact_Icc.image Complex.continuous_ofReal
  rw [eigenvalueMeasure_eq_smul_sum_dirac N A hA]
  have hi (i : Fin (N : ℕ)) : ((hA.eigenvalues i : ℝ) : ℂ) ∈ Complex.ofReal '' Icc (-M) M :=
    ⟨hA.eigenvalues i, abs_le.mp ((abs_eigenvalue_le_operatorNorm N A hA i).trans hM), rfl⟩
  simp [hK.isClosed.measurableSet.compl, hi]

/-- A weak limit of uniformly operator-bounded Hermitian empirical laws has compact real support. -/
theorem support_weakLimit_hermitian_subset {ι : Type*} {l : Filter ι} [l.NeBot]
    (N : ι → Size) (A : ∀ i, Mat (N i)) (hA : ∀ i, (A i).IsHermitian)
    (M : ℝ) (hM : ∀ i, operatorNorm (N i) (A i) ≤ M)
    (ν : Measure ℂ) (hν : IsProbabilityMeasure ν)
    (hw : Weakly l (fun i => eigenvalueMeasure (N i) (A i)) ν) :
    ν.support ⊆ Complex.ofReal '' Icc (-M) M := by
  have hK : IsCompact (Complex.ofReal '' Icc (-M) M) :=
    isCompact_Icc.image Complex.continuous_ofReal
  exact ν.support_subset_of_isClosed hK.isClosed
    (hw.measure_compl_eq_zero_of_isClosed
      (fun i => isProbabilityMeasure_eigenvalueMeasure (N i) (A i)) hν hK.isClosed
      (fun i => eigenvalueMeasure_compl_realInterval (N i) (A i) (hA i) M (hM i)))

theorem isCompact_support_weakLimit_hermitian {ι : Type*} {l : Filter ι} [l.NeBot]
    (N : ι → Size) (A : ∀ i, Mat (N i)) (hA : ∀ i, (A i).IsHermitian)
    (M : ℝ) (hM : ∀ i, operatorNorm (N i) (A i) ≤ M)
    (ν : Measure ℂ) (hν : IsProbabilityMeasure ν)
    (hw : Weakly l (fun i => eigenvalueMeasure (N i) (A i)) ν) :
    IsCompact ν.support :=
  (isCompact_Icc.image Complex.continuous_ofReal).of_isClosed_subset ν.isClosed_support
    (support_weakLimit_hermitian_subset N A hA M hM ν hν hw)

/-- The real limit law in the deformed-Hermitian setup has bounded support. -/
theorem support_realWeakLimit_hermitian_subset {ι : Type*} {l : Filter ι} [l.NeBot]
    (N : ι → Size) (A : ∀ i, Mat (N i)) (hA : ∀ i, (A i).IsHermitian)
    (M : ℝ) (hM : ∀ i, operatorNorm (N i) (A i) ≤ M)
    (ν : Measure ℝ) (hν : IsProbabilityMeasure ν)
    (hw : Weakly l (fun i => eigenvalueMeasure (N i) (A i)) (ν.map Complex.ofReal)) :
    ν.support ⊆ Icc (-M) M := by
  have := hν
  have hK : IsCompact (Complex.ofReal '' Icc (-M) M) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hz := hw.measure_compl_eq_zero_of_isClosed
    (fun i => isProbabilityMeasure_eigenvalueMeasure (N i) (A i))
    (inferInstance : IsProbabilityMeasure (ν.map Complex.ofReal)) hK.isClosed
    (fun i => eigenvalueMeasure_compl_realInterval (N i) (A i) (hA i) M (hM i))
  rw [Measure.map_apply Complex.measurable_ofReal hK.isClosed.measurableSet.compl] at hz
  have he : Complex.ofReal ⁻¹' (Complex.ofReal '' Icc (-M) M)ᶜ = (Icc (-M) M)ᶜ := by
    ext x
    simp
  rw [he] at hz
  exact ν.support_subset_of_isClosed isClosed_Icc hz

theorem isCompact_support_realWeakLimit_hermitian {ι : Type*} {l : Filter ι} [l.NeBot]
    (N : ι → Size) (A : ∀ i, Mat (N i)) (hA : ∀ i, (A i).IsHermitian)
    (M : ℝ) (hM : ∀ i, operatorNorm (N i) (A i) ≤ M)
    (ν : Measure ℝ) (hν : IsProbabilityMeasure ν)
    (hw : Weakly l (fun i => eigenvalueMeasure (N i) (A i)) (ν.map Complex.ofReal)) :
    IsCompact ν.support :=
  isCompact_Icc.of_isClosed_subset ν.isClosed_support
    (support_realWeakLimit_hermitian_subset N A hA M hM ν hν hw)

end HeatFlow
