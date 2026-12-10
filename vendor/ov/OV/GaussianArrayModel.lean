module

public import OV.RankOneConvergence
public import Mathlib.Probability.Independence.InfinitePi

/-! # A concrete probability space for equation (8)'s Gaussian families -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OV.MatrixModel

noncomputable def gaussianColumnLaw : Measure (ℕ → ℂ) :=
  Measure.infinitePi (fun _ : ℕ => standardComplexGaussian)

instance gaussianColumnLaw_probability : IsProbabilityMeasure gaussianColumnLaw := by
  unfold gaussianColumnLaw
  infer_instance

noncomputable def gaussianFamilyLaw : Measure (ℕ → ℕ → ℂ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianColumnLaw)

instance gaussianFamilyLaw_probability : IsProbabilityMeasure gaussianFamilyLaw := by
  unfold gaussianFamilyLaw
  infer_instance

theorem gaussianFamilyLaw_map_column (k : ℕ) :
    gaussianFamilyLaw.map (fun s => s k) = gaussianColumnLaw :=
  Measure.infinitePi_map_eval _ k

theorem gaussianFamilyLaw_map_coordinate (k i : ℕ) :
    gaussianFamilyLaw.map (fun s => s k i) = standardComplexGaussian := by
  have he : (fun s : ℕ → ℕ → ℂ => s k i) = (fun v : ℕ → ℂ => v i) ∘ (fun s => s k) := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianFamilyLaw_map_column]
  exact Measure.infinitePi_map_eval _ i

theorem gaussianFamilyLaw_columns_independent :
    iIndepFun (fun k (s : ℕ → ℕ → ℂ) => s k) gaussianFamilyLaw :=
  iIndepFun_infinitePi (fun _ => measurable_id)

theorem gaussianFamilyLaw_coordinates_independent (k : ℕ) :
    iIndepFun (fun i (s : ℕ → ℕ → ℂ) => s k i) gaussianFamilyLaw := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  simp_rw [gaussianFamilyLaw_map_coordinate]
  exact gaussianFamilyLaw_map_column k

theorem gaussianFamilyLaw_ae_summable (a : ℕ → ℝ) (ha : Summable (fun k => (a k) ^ 2)) :
    ∀ᵐ s ∂gaussianFamilyLaw, ∀ i j, Summable
      (fun k => (a k : ℂ) * (centeredRankOne (s k)).val i j)
      (SummationFilter.conditional ℕ) := by
  exact ae_rankOneSeries_summable gaussianFamilyLaw a ha (fun k s => s k)
    (fun _ => by fun_prop) gaussianFamilyLaw_columns_independent
    gaussianFamilyLaw_coordinates_independent gaussianFamilyLaw_map_coordinate

theorem gaussianFamilyLaw_ae_partial_tendsto (a : ℕ → ℝ) (ha : Summable (fun k => (a k) ^ 2)) :
    ∀ᵐ s ∂gaussianFamilyLaw, ∀ i j, Tendsto (fun n => rankOnePartial a s n i j)
      atTop (𝓝 ((rankOneSeries a s).val i j)) := by
  filter_upwards [gaussianFamilyLaw_ae_summable a ha] with s hs
  exact fun i j => rankOnePartial_tendsto a s i j (hs i j)

/-- Two independent families, retaining the exact Gaussian normalization. -/
noncomputable def gaussianSignedFamilyLaw : Measure ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) :=
  gaussianFamilyLaw.prod gaussianFamilyLaw

instance gaussianSignedFamilyLaw_probability : IsProbabilityMeasure gaussianSignedFamilyLaw := by
  unfold gaussianSignedFamilyLaw
  infer_instance

theorem gaussianSignedFamilyLaw_independent :
    IndepFun Prod.fst Prod.snd gaussianSignedFamilyLaw := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  simp [gaussianSignedFamilyLaw]

/-- One common event for both signs, all matrix entries, and their ordered
partial sums. This validates the infinite series appearing in equation (8). -/
theorem equation8_ae_series_converge (ω : Parameters) :
    ∀ᵐ s ∂gaussianSignedFamilyLaw, ∀ i j,
      Tendsto (fun n => rankOnePartial ω.pos s.1 n i j) atTop
        (𝓝 ((rankOneSeries ω.pos s.1).val i j)) ∧
      Tendsto (fun n => rankOnePartial ω.neg s.2 n i j) atTop
        (𝓝 ((rankOneSeries ω.neg s.2).val i j)) := by
  have hp := (measurePreserving_fst (μ := gaussianFamilyLaw) (ν := gaussianFamilyLaw)).quasiMeasurePreserving.ae
    (gaussianFamilyLaw_ae_partial_tendsto ω.pos ω.pos_sq_summable)
  have hn := (measurePreserving_snd (μ := gaussianFamilyLaw) (ν := gaussianFamilyLaw)).quasiMeasurePreserving.ae
    (gaussianFamilyLaw_ae_partial_tendsto ω.neg ω.neg_sq_summable)
  filter_upwards [hp, hn] with s hs ht
  exact fun i j => ⟨hs i j, ht i j⟩

end OV.MatrixModel
