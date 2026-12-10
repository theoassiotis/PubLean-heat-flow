module

public import OV.DiagonalDetermination

/-! # The Gaussian and centered Gamma diagonal law of equation (8)

This is a distributional identity for the actual probability model. All Gamma
variables have shape one and rate one; summation is in the natural order.
No assertion about the pure boundary law is an input to these results.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace OV.MatrixModel

noncomputable def gammaSequenceLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gammaMeasure 1 1)

instance gammaSequenceLaw_probability : IsProbabilityMeasure gammaSequenceLaw := by
  have : IsProbabilityMeasure (gammaMeasure 1 1) := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  unfold gammaSequenceLaw
  infer_instance

noncomputable def centeredGammaSeries (a : ℕ → ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑'[SummationFilter.conditional ℕ] k, a k * (u k - 1)

theorem measurable_centeredGammaSeries (a : ℕ → ℝ) : Measurable (centeredGammaSeries a) := by
  apply StronglyMeasurable.measurable
  exact StronglyMeasurable.tsum (fun k => by fun_prop)

theorem centeredRankOne_diagonal (v : ℕ → ℂ) (i : ℕ) :
    (centeredRankOne v).val i i = ((‖v i‖ ^ 2 - 1 : ℝ) : ℂ) := by
  simp only [centeredRankOne, ite_true, Complex.ofReal_sub, Complex.ofReal_one]
  rw [show star (v i) = conj (v i) from rfl, Complex.mul_conj']
  norm_cast

theorem rankOneSeries_diagonal (a : ℕ → ℝ) (s : ℕ → ℕ → ℂ) (i : ℕ) :
    (rankOneSeries a s).val i i =
      (centeredGammaSeries a (fun k => ‖s k i‖ ^ 2) : ℂ) := by
  change (∑'[SummationFilter.conditional ℕ] k, (a k : ℂ) * (centeredRankOne (s k)).val i i) = _
  simp_rw [centeredRankOne_diagonal, ← Complex.ofReal_mul]
  exact (Complex.ofReal_tsum _).symm

theorem gaussianFamilyLaw_map_normSq_row (i : ℕ) :
    gaussianFamilyLaw.map (fun s k => ‖s k i‖ ^ 2) = gammaSequenceLaw := by
  have hi : iIndepFun (fun k (s : ℕ → ℕ → ℂ) => ‖s k i‖ ^ 2) gaussianFamilyLaw :=
    gaussianFamilyLaw_columns_independent.comp (fun _ v => ‖v i‖ ^ 2) (fun _ => by fun_prop)
  have he := hi.map_fun_eq_infinitePi_map (fun _ => by fun_prop)
  have hs (k : ℕ) : gaussianFamilyLaw.map (fun s => ‖s k i‖ ^ 2) = gammaMeasure 1 1 := by
    have hh : (fun s : ℕ → ℕ → ℂ => ‖s k i‖ ^ 2) =
        (fun z : ℂ => ‖z‖ ^ 2) ∘ (fun s => s k i) := rfl
    rw [hh, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianFamilyLaw_map_coordinate,
      standardComplexGaussian_normSq_gamma]
  simp_rw [hs] at he
  exact he

theorem rankOneSeriesLaw_diagonal (a : ℕ → ℝ) (i : ℕ) :
    (rankOneSeriesLaw a : Measure InfiniteHermitian).map (fun A => (A.val i i).re) =
      gammaSequenceLaw.map (centeredGammaSeries a) := by
  have hd : Measurable (fun A : InfiniteHermitian => (A.val i i).re) :=
    (measurable_pi_apply i).comp measurable_infiniteRealDiagonal
  change (gaussianFamilyLaw.map (rankOneSeries a)).map (fun A => (A.val i i).re) = _
  rw [Measure.map_map hd (measurable_rankOneSeries a)]
  have he : (fun A : InfiniteHermitian => (A.val i i).re) ∘ rankOneSeries a =
      centeredGammaSeries a ∘ (fun s k => ‖s k i‖ ^ 2) := by
    funext s
    simp [rankOneSeries_diagonal]
  rw [he, ← Measure.map_map (measurable_centeredGammaSeries a) (by fun_prop),
    gaussianFamilyLaw_map_normSq_row]

noncomputable def diagonalInputLaw : Measure (ℝ × ((ℕ → ℝ) × (ℕ → ℝ))) :=
  (gaussianReal 0 1).prod (gammaSequenceLaw.prod gammaSequenceLaw)

instance diagonalInputLaw_probability : IsProbabilityMeasure diagonalInputLaw := by
  unfold diagonalInputLaw
  infer_instance

noncomputable def diagonalSeries (ω : Parameters) (s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ))) : ℝ :=
  ω.gamma1 + Real.sqrt ω.gamma2 * s.1 +
    centeredGammaSeries ω.pos s.2.1 - centeredGammaSeries ω.neg s.2.2

theorem measurable_diagonalSeries (ω : Parameters) : Measurable (diagonalSeries ω) := by
  have hp : Measurable (fun s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => centeredGammaSeries ω.pos s.2.1) :=
    (measurable_centeredGammaSeries ω.pos).comp (by fun_prop)
  have hn : Measurable (fun s : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => centeredGammaSeries ω.neg s.2.2) :=
    (measurable_centeredGammaSeries ω.neg).comp (by fun_prop)
  exact ((measurable_const.add (measurable_const.mul measurable_fst)).add hp).sub hn

/-- Every diagonal entry of equation (8) has the prescribed independent
Gaussian plus centered Gamma-series distribution, with the exact parameters.
This theorem specifies the marginal law of each diagonal entry. -/
theorem equation8Law_diagonal (ω : Parameters) (i : ℕ) :
    (equation8Law ω : Measure InfiniteHermitian).map (fun A => (A.val i i).re) =
      diagonalInputLaw.map (diagonalSeries ω) := by
  let d : InfiniteHermitian → ℝ := fun A => (A.val i i).re
  have hd : Measurable d := (measurable_pi_apply i).comp measurable_infiniteRealDiagonal
  let q : (ℕ → ℕ → ℂ) → ℕ → ℝ := fun s k => ‖s k i‖ ^ 2
  have hq : Measurable q := by dsimp [q]; fun_prop
  let T := Prod.map d (Prod.map q q)
  have hmT : Measurable T := hd.prodMap (hq.prodMap hq)
  have hT : equation8InputLaw.map T = diagonalInputLaw := by
    change (gueLaw.prod (gaussianFamilyLaw.prod gaussianFamilyLaw)).map T = _
    rw [← Measure.map_prod_map gueLaw _ hd (hq.prodMap hq),
      ← Measure.map_prod_map gaussianFamilyLaw gaussianFamilyLaw hq hq]
    rw [show gueLaw.map d = gaussianReal 0 1 from gueLaw_diagonal_map i,
      show gaussianFamilyLaw.map q = gammaSequenceLaw from gaussianFamilyLaw_map_normSq_row i]
    rfl
  change (equation8InputLaw.map (fun s => equation8 ω s.1 s.2.1 s.2.2)).map d = _
  rw [Measure.map_map hd (measurable_equation8 ω)]
  have he : d ∘ (fun s => equation8 ω s.1 s.2.1 s.2.2) = diagonalSeries ω ∘ T := by
    funext s
    dsimp [d, equation8, diagonalSeries, T, q]
    rw [rankOneSeries_diagonal, rankOneSeries_diagonal]
    simp
  rw [he, ← Measure.map_map (measurable_diagonalSeries ω) hmT, hT]

end OV.MatrixModel
