module

public import OV.GammaDiagonalLaw

/-! # The joint diagonal law of the concrete equation (8) model -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace OV.Series

/-- Pairing independent product sequences gives the product of the paired
coordinate laws. The proof checks finite restrictions, with no countability
or identical-distribution assumption. -/
theorem infinitePi_prod_pair {I S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : I → Measure S) (ν : I → Measure T)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
      (fun s i => (s.1 i, s.2 i)) = Measure.infinitePi (fun i => (μ i).prod (ν i)) := by
  symm
  apply (Measure.isProjectiveLimit_infinitePi (fun i => (μ i).prod (ν i))).unique
  intro J
  rw [Measure.map_map J.measurable_restrict (by fun_prop)]
  let e := MeasurableEquiv.arrowProdEquivProdArrow S T J
  have he : J.restrict ∘ (fun (s : (I → S) × (I → T)) i => (s.1 i, s.2 i)) =
      e.symm ∘ Prod.map J.restrict J.restrict := rfl
  rw [he, ← Measure.map_map e.symm.measurable (J.measurable_restrict.prodMap J.measurable_restrict),
    ← Measure.map_prod_map _ _ J.measurable_restrict J.measurable_restrict,
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  exact (measurePreserving_arrowProdEquivProdArrow S T J (fun i => μ i) (fun i => ν i)).symm.map_eq

end OV.Series

namespace OV.MatrixModel

theorem gaussianFamilyLaw_map_row (i : ℕ) :
    gaussianFamilyLaw.map (fun s k => s k i) = gaussianColumnLaw := by
  have hi := gaussianFamilyLaw_columns_independent.comp
    (fun _ (v : ℕ → ℂ) => v i) (fun _ => measurable_pi_apply i)
  have he := hi.map_fun_eq_infinitePi_map (fun _ => by fun_prop)
  simp only [Function.comp_def] at he
  simp_rw [gaussianFamilyLaw_map_coordinate] at he
  exact he

theorem gaussianFamilyLaw_rows_independent :
    iIndepFun (fun i (s : ℕ → ℕ → ℂ) k => s k i) gaussianFamilyLaw := by
  have hall : iIndepFun (fun (p : ℕ × ℕ) (s : ℕ → ℕ → ℂ) => s p.1 p.2) gaussianFamilyLaw :=
    iIndepFun_uncurry_infinitePi' (fun (_ : ℕ) (_ : ℕ) => standardComplexGaussian)
      (fun _ _ => measurable_id)
  let X : ℕ → ℕ → (ℕ → ℕ → ℂ) → ℂ := fun i k s => s k i
  have hindex : Function.Injective (fun p : (i : ℕ) × ℕ => (p.2, p.1)) :=
    (Equiv.prodComm ℕ ℕ).injective.comp (Equiv.sigmaEquivProd ℕ ℕ).injective
  have hx : iIndepFun (fun (p : (i : ℕ) × ℕ) s => X p.1 p.2 s) gaussianFamilyLaw :=
    hall.precomp (g := fun p : (i : ℕ) × ℕ => (p.2, p.1)) hindex
  exact OV.Series.iIndepFun_curry gaussianFamilyLaw X (fun _ _ => by fun_prop) hx

theorem gaussianFamilyLaw_transpose :
    gaussianFamilyLaw.map (fun s i k => s k i) = gaussianFamilyLaw := by
  have he := gaussianFamilyLaw_rows_independent.map_fun_eq_infinitePi_map
    (fun _ => by fun_prop)
  simp_rw [gaussianFamilyLaw_map_row] at he
  exact he

theorem gaussianFamilyLaw_map_normSq_rows :
    gaussianFamilyLaw.map (fun s i k => ‖s k i‖ ^ 2) =
      Measure.infinitePi (fun _ : ℕ => gammaSequenceLaw) := by
  have hi := gaussianFamilyLaw_rows_independent.comp
    (fun _ (v : ℕ → ℂ) k => ‖v k‖ ^ 2) (fun _ => by fun_prop)
  have he := hi.map_fun_eq_infinitePi_map (fun _ => by fun_prop)
  simp only [Function.comp_def] at he
  simp_rw [gaussianFamilyLaw_map_normSq_row] at he
  exact he

theorem gueLaw_realDiagonal :
    gueLaw.map infiniteRealDiagonal = Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1) := by
  rw [gueLaw, Measure.map_map measurable_infiniteRealDiagonal measurable_gueFromCoordinates]
  have he : infiniteRealDiagonal ∘ gueFromCoordinates = (Prod.fst : GUECoordinates → ℕ → ℝ) := by
    funext s i
    simp [infiniteRealDiagonal, gueFromCoordinates]
  rw [he, gueCoordinatesLaw, Measure.map_fst_prod]
  simp

/-- The actual input law of equation (8), viewed by diagonal coordinate, is
the independent product of its Gaussian/Gamma input laws. -/
theorem equation8InputLaw_diagonal_inputs :
    equation8InputLaw.map
      (fun s i => (infiniteRealDiagonal s.1 i,
        ((fun k => ‖s.2.1 k i‖ ^ 2), (fun k => ‖s.2.2 k i‖ ^ 2)))) =
      Measure.infinitePi (fun _ : ℕ => diagonalInputLaw) := by
  let q : (ℕ → ℕ → ℂ) → ℕ → ℕ → ℝ := fun s i k => ‖s k i‖ ^ 2
  have hq : Measurable q := by dsimp [q]; fun_prop
  let V := Prod.map infiniteRealDiagonal (Prod.map q q)
  have hmV : Measurable V := measurable_infiniteRealDiagonal.prodMap (hq.prodMap hq)
  have hV : equation8InputLaw.map V =
      (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)).prod
        ((Measure.infinitePi (fun _ : ℕ => gammaSequenceLaw)).prod
         (Measure.infinitePi (fun _ : ℕ => gammaSequenceLaw))) := by
    change (gueLaw.prod (gaussianFamilyLaw.prod gaussianFamilyLaw)).map V = _
    rw [← Measure.map_prod_map gueLaw _ measurable_infiniteRealDiagonal (hq.prodMap hq),
      ← Measure.map_prod_map gaussianFamilyLaw gaussianFamilyLaw hq hq,
      gueLaw_realDiagonal,
      show gaussianFamilyLaw.map q = Measure.infinitePi (fun _ : ℕ => gammaSequenceLaw) from
        gaussianFamilyLaw_map_normSq_rows]
  let pairG : ((ℕ → ℝ) × ((ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ))) →
      ℕ → ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) := fun s i => (s.1 i, (s.2.1 i, s.2.2 i))
  have he : (fun s i => (infiniteRealDiagonal s.1 i,
      ((fun k => ‖s.2.1 k i‖ ^ 2), (fun k => ‖s.2.2 k i‖ ^ 2)))) = pairG ∘ V := rfl
  rw [he, ← Measure.map_map (by dsimp [pairG]; fun_prop) hmV, hV]
  have hp : pairG =
      (fun (s : (ℕ → ℝ) × (ℕ → (ℕ → ℝ) × (ℕ → ℝ))) i => (s.1 i, s.2 i)) ∘
      Prod.map id (fun (s : (ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ)) i => (s.1 i, s.2 i)) := rfl
  rw [hp, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ measurable_id (by fun_prop),
    Measure.map_id, OV.Series.infinitePi_prod_pair, OV.Series.infinitePi_prod_pair]
  rfl

/-- All diagonal entries of equation (8) are independent and identically
distributed with the explicitly constructed Gaussian/centered-Gamma law. -/
theorem equation8Law_joint_diagonal (ω : Parameters) :
    (equation8Law ω : Measure InfiniteHermitian).map infiniteRealDiagonal =
      Measure.infinitePi (fun _ : ℕ => diagonalInputLaw.map (diagonalSeries ω)) := by
  change (equation8InputLaw.map (fun s => equation8 ω s.1 s.2.1 s.2.2)).map infiniteRealDiagonal = _
  rw [Measure.map_map measurable_infiniteRealDiagonal (measurable_equation8 ω)]
  let T := fun (s : InfiniteHermitian × ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ))) i => (infiniteRealDiagonal s.1 i,
    ((fun k => ‖s.2.1 k i‖ ^ 2), (fun k => ‖s.2.2 k i‖ ^ 2)))
  have hmT : Measurable T := by
    dsimp [T, infiniteRealDiagonal]
    exact Measurable.of_eval (fun i =>
      (((measurable_pi_apply i).comp measurable_infiniteRealDiagonal).comp measurable_fst).prodMk (by fun_prop))
  have he : infiniteRealDiagonal ∘ (fun s => equation8 ω s.1 s.2.1 s.2.2) =
      (fun v i => diagonalSeries ω (v i)) ∘ T := by
    funext s i
    dsimp [T, infiniteRealDiagonal, equation8, diagonalSeries]
    rw [rankOneSeries_diagonal, rankOneSeries_diagonal]
    simp
  have hmD : Measurable (fun (v : ℕ → ℝ × ((ℕ → ℝ) × (ℕ → ℝ))) i => diagonalSeries ω (v i)) :=
    Measurable.of_eval (fun i => (measurable_diagonalSeries ω).comp (measurable_pi_apply i))
  rw [he, ← Measure.map_map hmD hmT,
    equation8InputLaw_diagonal_inputs, Measure.infinitePi_map_pi _ (fun _ => measurable_diagonalSeries ω)]

end OV.MatrixModel
