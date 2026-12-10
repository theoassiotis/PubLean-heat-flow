module

public import OV.RankOneInvariance
public import OV.WeakInvariance

/-! # Unitary invariance of the convergent Gaussian rank-one series -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp Filter Finset
open scoped Topology

namespace OV.MatrixModel

def finiteRankOnePartial {N : ℕ} (a : ℕ → ℝ) (n : ℕ)
    (v : ℕ → EuclideanSpace ℂ (Fin N)) : Hermitian N :=
  ⟨∑ k ∈ range n, (a k : ℂ) • (finiteCenteredRankOne (v k)).val, by
    change star (∑ k ∈ range n, (a k : ℂ) • (finiteCenteredRankOne (v k)).val) = _
    rw [star_sum]
    apply sum_congr rfl
    intro k _
    rw [star_smul, (finiteCenteredRankOne (v k)).property.star_eq]
    simp⟩

theorem measurable_finiteRankOnePartial {N : ℕ} (a : ℕ → ℝ) (n : ℕ) :
    Measurable (@finiteRankOnePartial N a n) := by
  apply Measurable.subtype_mk
  apply Finset.measurable_sum
  intro k _
  have hk : Measurable (fun v : ℕ → EuclideanSpace ℂ (Fin N) =>
      (finiteCenteredRankOne (v k)).val) :=
    measurable_subtype_coe.comp ((continuous_finiteCenteredRankOne N).measurable.comp
      (measurable_pi_apply k))
  exact (measurable_const : Measurable (fun _ : ℕ → EuclideanSpace ℂ (Fin N) => (a k : ℂ))).smul hk

theorem finiteRankOnePartial_unitary {N : ℕ} (U : UnitaryMatrix N)
    (a : ℕ → ℝ) (n : ℕ) (v : ℕ → EuclideanSpace ℂ (Fin N)) :
    finiteRankOnePartial a n (fun k => unitaryVectorEquiv U (v k)) =
      conjugate U (finiteRankOnePartial a n v) := by
  apply Subtype.ext
  change (∑ k ∈ range n, (a k : ℂ) • (finiteCenteredRankOne (unitaryVectorEquiv U (v k))).val) =
    (U : Matrix (Fin N) (Fin N) ℂ) *
      (∑ k ∈ range n, (a k : ℂ) • (finiteCenteredRankOne (v k)).val) * star (U : Matrix (Fin N) (Fin N) ℂ)
  simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    finiteCenteredRankOne_unitary]
  rfl

noncomputable def finiteGaussianFamilyLaw (N : ℕ) :
    Measure (ℕ → EuclideanSpace ℂ (Fin N)) :=
  Measure.infinitePi (fun _ : ℕ => standardComplexVectorLaw N)

instance finiteGaussianFamilyLaw_probability (N : ℕ) :
    IsProbabilityMeasure (finiteGaussianFamilyLaw N) := by
  unfold finiteGaussianFamilyLaw
  infer_instance

theorem finiteGaussianFamilyLaw_unitary {N : ℕ} (U : UnitaryMatrix N) :
    (finiteGaussianFamilyLaw N).map (fun v k => unitaryVectorEquiv U (v k)) =
      finiteGaussianFamilyLaw N := by
  rw [finiteGaussianFamilyLaw, Measure.infinitePi_map_pi _
    (fun _ => (unitaryVectorEquiv U).continuous.measurable)]
  simp_rw [standardComplexVectorLaw_unitary]

theorem finiteRankOnePartial_invariant (N : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    UnitarilyInvariant ((finiteGaussianFamilyLaw N).map (finiteRankOnePartial a n)) := by
  intro U
  have hU : Measurable (conjugate U) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.map_map hU (measurable_finiteRankOnePartial a n)]
  have he : conjugate U ∘ finiteRankOnePartial a n =
      finiteRankOnePartial a n ∘ (fun v k => unitaryVectorEquiv U (v k)) := by
    funext v
    exact (finiteRankOnePartial_unitary U a n v).symm
  rw [he, ← Measure.map_map (measurable_finiteRankOnePartial a n) (by
    exact Measurable.of_eval (fun k => (unitaryVectorEquiv U).continuous.measurable.comp (measurable_pi_apply k))),
    finiteGaussianFamilyLaw_unitary]

theorem gaussianFamilyLaw_firstCoordinates (N : ℕ) :
    gaussianFamilyLaw.map (fun s k => firstCoordinates N (s k)) = finiteGaussianFamilyLaw N := by
  rw [gaussianFamilyLaw, Measure.infinitePi_map_pi _ (fun _ => measurable_firstCoordinates N)]
  simp_rw [gaussianColumnLaw_firstCoordinates]
  rfl

theorem finiteRankOnePartial_entry (N : ℕ) (a : ℕ → ℝ) (n : ℕ)
    (s : ℕ → ℕ → ℂ) (i j : Fin N) :
    (finiteRankOnePartial a n (fun k => firstCoordinates N (s k))).val i j =
      rankOnePartial a s n i.val j.val := by
  simp [finiteRankOnePartial, rankOnePartial, finiteCenteredRankOne, firstCoordinates,
    centeredRankOne, Matrix.vecMulVec_apply, Matrix.one_apply, Fin.ext_iff]

noncomputable def rankOneSeriesLaw (a : ℕ → ℝ) : ProbabilityMeasure InfiniteHermitian :=
  ⟨gaussianFamilyLaw.map (rankOneSeries a), by infer_instance⟩

/-- The actual Gaussian rank-one series has a U(infinity)-invariant law.
The only coefficient assumption is square summability. -/
theorem rankOneSeriesLaw_invariant (a : ℕ → ℝ) (ha : Summable (fun k => (a k) ^ 2)) :
    InfiniteInvariant (rankOneSeriesLaw a : Measure InfiniteHermitian) := by
  intro N
  change UnitarilyInvariant ((gaussianFamilyLaw.map (rankOneSeries a)).map (corner N))
  rw [Measure.map_map (measurable_corner N) (measurable_rankOneSeries a)]
  let Fn : ℕ → (ℕ → ℕ → ℂ) → Hermitian N := fun n s =>
    finiteRankOnePartial a n (fun k => firstCoordinates N (s k))
  have hm (n : ℕ) : Measurable (Fn n) :=
    (measurable_finiteRankOnePartial a n).comp
      (Measurable.of_eval (fun k => (measurable_firstCoordinates N).comp (measurable_pi_apply k)))
  apply unitarilyInvariant_of_ae_tendsto gaussianFamilyLaw Fn
    (corner N ∘ rankOneSeries a) hm ((measurable_corner N).comp (measurable_rankOneSeries a))
  · filter_upwards [gaussianFamilyLaw_ae_partial_tendsto a ha] with s hs
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun n => (Fn n s).val i j) atTop (𝓝 ((rankOneSeries a s).val i.val j.val))
    simpa only [Fn, finiteRankOnePartial_entry] using hs i.val j.val
  · intro n
    have hfirst : Measurable (fun (s : ℕ → ℕ → ℂ) k => firstCoordinates N (s k)) :=
      Measurable.of_eval (fun k => (measurable_firstCoordinates N).comp (measurable_pi_apply k))
    have he : Fn n = finiteRankOnePartial a n ∘
        (fun s k => firstCoordinates N (s k)) := rfl
    rw [he, ← Measure.map_map (measurable_finiteRankOnePartial a n) hfirst,
      gaussianFamilyLaw_firstCoordinates]
    exact finiteRankOnePartial_invariant N a n

end OV.MatrixModel
