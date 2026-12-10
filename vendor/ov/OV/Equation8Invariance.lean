module

public import OV.GUEIdentification

/-! # The equation (8) probability measure is invariant -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace OV.MatrixModel

noncomputable def finiteEquation8 {N : ℕ} (ω : Parameters)
    (s : Hermitian N × (Hermitian N × Hermitian N)) : Hermitian N :=
  ⟨(ω.gamma1 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
    (Real.sqrt ω.gamma2 : ℂ) • s.1.val + s.2.1.val - s.2.2.val, by
    exact (((Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).add
      (s.1.property.smul (by simp [IsSelfAdjoint]))).add s.2.1.property).sub s.2.2.property⟩

theorem measurable_finiteEquation8 (N : ℕ) (ω : Parameters) : Measurable (@finiteEquation8 N ω) := by
  apply Measurable.subtype_mk
  have hG : Measurable (fun s : Hermitian N × (Hermitian N × Hermitian N) => s.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  have hX : Measurable (fun s : Hermitian N × (Hermitian N × Hermitian N) => s.2.1.val) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have hY : Measurable (fun s : Hermitian N × (Hermitian N × Hermitian N) => s.2.2.val) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  have hs : Measurable (fun s : Hermitian N × (Hermitian N × Hermitian N) =>
      (Real.sqrt ω.gamma2 : ℂ) • s.1.val) :=
    (measurable_const : Measurable (fun _ : Hermitian N × (Hermitian N × Hermitian N) =>
      (Real.sqrt ω.gamma2 : ℂ))).smul hG
  have hconst : Measurable (fun _ : Hermitian N × (Hermitian N × Hermitian N) =>
      (ω.gamma1 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := measurable_const
  exact ((hconst.add hs).add hX).sub hY

theorem finiteEquation8_conjugate {N : ℕ} (ω : Parameters) (U : UnitaryMatrix N)
    (s : Hermitian N × (Hermitian N × Hermitian N)) :
    finiteEquation8 ω (conjugate U s.1, (conjugate U s.2.1, conjugate U s.2.2)) =
      conjugate U (finiteEquation8 ω s) := by
  apply Subtype.ext
  change _ = (U : Matrix (Fin N) (Fin N) ℂ) *
    ((ω.gamma1 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      (Real.sqrt ω.gamma2 : ℂ) • s.1.val + s.2.1.val - s.2.2.val) * star (U : Matrix (Fin N) (Fin N) ℂ)
  have hU := Unitary.coe_mul_star_self U
  simp only [Unitary.coe_star] at hU
  rw [mul_sub, sub_mul, mul_add, add_mul, mul_add, add_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_one, hU]
  rfl

theorem finiteEquation8_law_invariant {N : ℕ} (ω : Parameters)
    (μG μX μY : Measure (Hermitian N))
    [IsProbabilityMeasure μG] [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hG : UnitarilyInvariant μG) (hX : UnitarilyInvariant μX) (hY : UnitarilyInvariant μY) :
    UnitarilyInvariant ((μG.prod (μX.prod μY)).map (finiteEquation8 ω)) := by
  intro U
  have hU : Measurable (conjugate U) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  let T := Prod.map (conjugate U) (Prod.map (conjugate U) (conjugate U))
  have hmT : Measurable T := hU.prodMap (hU.prodMap hU)
  have hT : (μG.prod (μX.prod μY)).map T = μG.prod (μX.prod μY) := by
    rw [← Measure.map_prod_map μG (μX.prod μY) hU (hU.prodMap hU),
      ← Measure.map_prod_map μX μY hU hU, hG, hX, hY]
  rw [Measure.map_map hU (measurable_finiteEquation8 N ω)]
  have he : conjugate U ∘ finiteEquation8 ω = finiteEquation8 ω ∘ T := by
    funext s
    exact (finiteEquation8_conjugate ω U s).symm
  rw [he, ← Measure.map_map (measurable_finiteEquation8 N ω) hmT, hT]

theorem corner_equation8 (N : ℕ) (ω : Parameters) (G : InfiniteHermitian)
    (xp xm : ℕ → ℕ → ℂ) :
    corner N (equation8 ω G xp xm) = finiteEquation8 ω
      (corner N G, (corner N (rankOneSeries ω.pos xp), corner N (rankOneSeries ω.neg xm))) := by
  apply Subtype.ext
  ext i j
  change (ω.gamma1 : ℂ) * (if i.val = j.val then 1 else 0) +
    (Real.sqrt ω.gamma2 : ℂ) * G.val i.val j.val +
    (rankOneSeries ω.pos xp).val i.val j.val - (rankOneSeries ω.neg xm).val i.val j.val = _
  simp [finiteEquation8, Matrix.one_apply, Fin.ext_iff, corner, Matrix.submatrix]

theorem equation8Law_corner (N : ℕ) (ω : Parameters) :
    (equation8Law ω : Measure InfiniteHermitian).map (corner N) =
      ((gueLaw.map (corner N)).prod
        (((rankOneSeriesLaw ω.pos : Measure InfiniteHermitian).map (corner N)).prod
         ((rankOneSeriesLaw ω.neg : Measure InfiniteHermitian).map (corner N)))).map (finiteEquation8 ω) := by
  let T : InfiniteHermitian × ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) →
      Hermitian N × (Hermitian N × Hermitian N) :=
    Prod.map (corner N) (Prod.map (corner N ∘ rankOneSeries ω.pos) (corner N ∘ rankOneSeries ω.neg))
  have hP := (measurable_corner N).comp (measurable_rankOneSeries ω.pos)
  have hM := (measurable_corner N).comp (measurable_rankOneSeries ω.neg)
  have hmT : Measurable T := (measurable_corner N).prodMap (hP.prodMap hM)
  have hT : equation8InputLaw.map T = (gueLaw.map (corner N)).prod
      (((rankOneSeriesLaw ω.pos : Measure InfiniteHermitian).map (corner N)).prod
       ((rankOneSeriesLaw ω.neg : Measure InfiniteHermitian).map (corner N))) := by
    change (gueLaw.prod (gaussianFamilyLaw.prod gaussianFamilyLaw)).map T = _
    rw [← Measure.map_prod_map gueLaw _ (measurable_corner N) (hP.prodMap hM),
      ← Measure.map_prod_map gaussianFamilyLaw gaussianFamilyLaw hP hM]
    congr 2
    · change gaussianFamilyLaw.map (corner N ∘ rankOneSeries ω.pos) =
        (gaussianFamilyLaw.map (rankOneSeries ω.pos)).map (corner N)
      exact (Measure.map_map (measurable_corner N) (measurable_rankOneSeries ω.pos)).symm
    · change gaussianFamilyLaw.map (corner N ∘ rankOneSeries ω.neg) =
        (gaussianFamilyLaw.map (rankOneSeries ω.neg)).map (corner N)
      exact (Measure.map_map (measurable_corner N) (measurable_rankOneSeries ω.neg)).symm
  change (equation8InputLaw.map (fun s => equation8 ω s.1 s.2.1 s.2.2)).map (corner N) = _
  rw [Measure.map_map (measurable_corner N) (measurable_equation8 ω)]
  have he : corner N ∘ (fun s => equation8 ω s.1 s.2.1 s.2.2) = finiteEquation8 ω ∘ T := by
    funext s
    exact corner_equation8 N ω s.1 s.2.1 s.2.2
  rw [he, ← Measure.map_map (measurable_finiteEquation8 N ω) hmT, hT]

/-- The concrete Gaussian/rank-one model in equation (8) defines an invariant
infinite Hermitian probability measure, with no boundary-classification input. -/
theorem equation8Law_invariant (ω : Parameters) :
    InfiniteInvariant (equation8Law ω : Measure InfiniteHermitian) := by
  intro N
  rw [equation8Law_corner]
  exact finiteEquation8_law_invariant ω _ _ _ (gueLaw_invariant N)
    (rankOneSeriesLaw_invariant ω.pos ω.pos_sq_summable N)
    (rankOneSeriesLaw_invariant ω.neg ω.neg_sq_summable N)

end OV.MatrixModel

namespace OV
open MatrixModel Filter Set
open scoped Topology

/-- The boundary hypotheses give convergence to the random parameter of the explicit equation (8) law.
The Dirac identification at the input parameter is a separate result,
`equation8Law_boundaryLaw` in `OV.PureBoundaryIdentification`. -/
theorem equation8_random_boundary_convergence (B : Orbital.BoundaryTheorems 1 zero_lt_one)
    (ω : Parameters) :
    ∃ η : InfiniteHermitian → Parameters, Measurable η ∧
      (equation8Law ω).map η = matrixBoundaryLaw B (equation8Law ω) (equation8Law_invariant ω) ∧
      ∀ᵐ A ∂(equation8Law ω : Measure InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) => Matrix.det (1 - (z / (N : ℂ)) • (corner N A).val))
          (E (η A)) atTop K :=
  theorem_3_1_convergence B (equation8Law ω) (equation8Law_invariant ω)

end OV
