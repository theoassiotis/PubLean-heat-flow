module

public import HeatFlow.SchurFlagChart
public import HeatFlow.SchurChartJacobian
import Mathlib.Tactic.Ring

/-! Finite disjoint Schur chart images under explicit measurable chamber hypotheses. -/

@[expose] public section
noncomputable section
open Matrix Polynomial Set MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HeatFlow

/-- The exact ordering assumptions on a measurable diagonal chamber. Availability
and order uniqueness are hypotheses; no particular complex ordering is asserted. -/
structure SchurOrderedChamber {n : ℕ} (C : Set (Fin n → ℂ)) : Prop where
  measurable : MeasurableSet C
  injective : ∀ a ∈ C, Function.Injective a
  unique : ∀ a ∈ C, ∀ b ∈ C,
    (∏ i, (X - Polynomial.C (a i))) = (∏ i, (X - Polynomial.C (b i))) → a = b
  available : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.charpoly.roots.Nodup →
    ∃ a ∈ C, A.charpoly = ∏ i, (X - Polynomial.C (a i))

def schurChamberUpperDomain {n : ℕ} (C : Set (Fin n → ℂ)) : Set (SchurUpperIndex n → ℂ) :=
  {u | (fun i => schurUpperOfCoordinates u i i) ∈ C}

def schurChartFrame {n : ℕ} (Q : Matrix.unitaryGroup (Fin n) ℂ) (x : SchurLowerIndex n → ℂ) :
    Matrix.unitaryGroup (Fin n) ℂ := Q * schurExponentialFrame x

theorem schurChartFrame_flag {n : ℕ} (Q : Matrix.unitaryGroup (Fin n) ℂ) (x : SchurLowerIndex n → ℂ) :
    schurFlag (schurChartFrame Q x) = schurConjugationHomeomorph Q (schurFlagSlice x) :=
  (schurConjugationHomeomorph_flag Q (schurExponentialFrame x)).symm

theorem continuous_schurFlagSlice {n : ℕ} : Continuous (@schurFlagSlice n) := by
  have he : Continuous (fun x : SchurLowerIndex n → ℂ => NormedSpace.exp (schurSkewOfLower x)) := by
    change Continuous (fun x : SchurLowerIndex n → ℂ => NormedSpace.exp (schurSkewOfLowerCLM x))
    apply continuous_iff_continuousAt.mpr
    intro x
    have hexp : AnalyticAt ℝ (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) (schurSkewOfLower x) := by
      apply NormedSpace.analyticAt_exp_of_mem_ball (𝕂 := ℝ)
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    exact (hexp.comp (schurSkewOfLowerCLM.analyticAt x)).continuousAt
  change Continuous (fun x : SchurLowerIndex n → ℂ =>
    NormedSpace.exp (schurSkewOfLower x) * schurFlagAnchor n * star (NormedSpace.exp (schurSkewOfLower x)))
  exact (he.mul continuous_const).mul he.star

def schurAngularPatch {n : ℕ} (Q : Matrix.unitaryGroup (Fin n) ℂ)
    (P : Set (Matrix (Fin n) (Fin n) ℂ)) : Set (SchurLowerIndex n → ℂ) :=
  schurFlagSliceNeighborhood n ∩
    (fun x => schurConjugationHomeomorph Q (schurFlagSlice x)) ⁻¹' P

theorem measurableSet_schurAngularPatch {n : ℕ} (Q : Matrix.unitaryGroup (Fin n) ℂ)
    (P : Set (Matrix (Fin n) (Fin n) ℂ)) (hP : MeasurableSet P) :
    MeasurableSet (schurAngularPatch Q P) :=
  (isOpen_schurFlagSliceNeighborhood n).measurableSet.inter
    (hP.preimage ((schurConjugationHomeomorph Q).continuous.comp continuous_schurFlagSlice).measurable)

theorem measurableSet_schurChamberUpperDomain {n : ℕ} {C : Set (Fin n → ℂ)}
    (hC : MeasurableSet C) : MeasurableSet (schurChamberUpperDomain C) := by
  apply hC.preimage
  apply Continuous.measurable
  apply continuous_pi
  intro i
  change Continuous (fun u : SchurUpperIndex n → ℂ => schurUpperOfCoordinatesCLM u i i)
  fun_prop

theorem schurExponentialCoordinateMap_eq_frame {n : ℕ}
    (Q : Matrix.unitaryGroup (Fin n) ℂ) (p : SchurCoordinates n) :
    schurExponentialCoordinateMap Q p = schurMatrixCoordinates
      (schurConjugationHomeomorph (schurChartFrame Q p.1) (schurUpperOfCoordinates p.2)) := by
  unfold schurExponentialCoordinateMap
  rw [schurExponentialMap_eq_unitary]
  congr 1
  change _ = (schurChartFrame Q p.1 : Matrix (Fin n) (Fin n) ℂ) *
    schurUpperOfCoordinates p.2 * star (schurChartFrame Q p.1 : Matrix (Fin n) (Fin n) ℂ)
  simp only [schurChartFrame, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

def schurCoordinateCertificate {n : ℕ} (Q : Matrix.unitaryGroup (Fin n) ℂ) (p : SchurCoordinates n) :
    UnitarySchurCertificate (schurMatrixCoordinates.symm (schurExponentialCoordinateMap Q p)) where
  unitary := schurChartFrame Q p.1
  triangular := schurUpperOfCoordinates p.2
  isUpperTriangular := schurUpperOfCoordinates_isUpperTriangular p.2
  reconstruct := by
    rw [schurExponentialCoordinateMap_eq_frame, LinearEquiv.symm_apply_apply]
    rfl

/-- Chamber uniqueness determines the flag of any Schur certificate in the chamber. -/
theorem schur_certificates_chamber_flag_eq {n : ℕ} {C : Set (Fin n → ℂ)}
    (hC : SchurOrderedChamber C) {A : Matrix (Fin n) (Fin n) ℂ}
    (s t : UnitarySchurCertificate A)
    (hs : (fun i => s.triangular i i) ∈ C) (ht : (fun i => t.triangular i i) ∈ C) :
    schurFlag s.unitary = schurFlag t.unitary := by
  have hd := hC.unique _ hs _ ht (s.charpoly_eq.symm.trans t.charpoly_eq)
  obtain ⟨d, hd', hf, _⟩ := s.phase_unique t (congrFun hd) (hC.injective _ hs)
  exact (schurFlag_eq_iff_phase _ _).mpr ⟨d, hd', hf⟩

/-- Matrix equality for two chamber charts forces equality of their actual frame flags. -/
theorem schur_coordinate_chamber_flag_eq {n : ℕ} {C : Set (Fin n → ℂ)}
    (hC : SchurOrderedChamber C) (Q R : Matrix.unitaryGroup (Fin n) ℂ)
    (p q : SchurCoordinates n) (hp : p.2 ∈ schurChamberUpperDomain C)
    (hq : q.2 ∈ schurChamberUpperDomain C)
    (he : schurExponentialCoordinateMap Q p = schurExponentialCoordinateMap R q) :
    schurFlag (schurChartFrame Q p.1) = schurFlag (schurChartFrame R q.1) := by
  let s := schurCoordinateCertificate Q p
  have hm := congrArg schurMatrixCoordinates.symm he
  let t : UnitarySchurCertificate (schurMatrixCoordinates.symm (schurExponentialCoordinateMap Q p)) :=
    ⟨schurChartFrame R q.1, schurUpperOfCoordinates q.2,
      schurUpperOfCoordinates_isUpperTriangular q.2,
      hm.trans (schurCoordinateCertificate R q).reconstruct⟩
  exact schur_certificates_chamber_flag_eq hC s t hp hq

/-- Each angular patch times the upper chamber is an injective actual Schur chart domain. -/
theorem injOn_schurExponentialCoordinateMap_chamber {n : ℕ} {C : Set (Fin n → ℂ)}
    (hC : SchurOrderedChamber C) (Q : Matrix.unitaryGroup (Fin n) ℂ)
    (P : Set (Matrix (Fin n) (Fin n) ℂ)) :
    Set.InjOn (schurExponentialCoordinateMap Q)
      (schurAngularPatch Q P ×ˢ schurChamberUpperDomain C) := by
  intro p hp q hq he
  have hf := schur_coordinate_chamber_flag_eq hC Q Q p q hp.2 hq.2 he
  rw [schurChartFrame_flag, schurChartFrame_flag] at hf
  have hs := (schurConjugationHomeomorph Q).injective hf
  have hlow : p.1 = q.1 := schurFlagSlice_injOn n hp.1.1.1 hq.1.1.1 hs
  have hm := congrArg schurMatrixCoordinates.symm he
  rw [schurExponentialCoordinateMap_eq_frame, schurExponentialCoordinateMap_eq_frame,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hlow] at hm
  have hu := (schurConjugationHomeomorph (schurChartFrame Q q.1)).injective hm
  have hup := congrArg schurUpperCoordinates hu
  apply Prod.ext hlow
  simpa only [schurUpperCoordinates_upper] using hup

/-- Disjoint angular flag pieces give disjoint full Schur chart images. -/
theorem pairwise_disjoint_schur_chart_images {n m : ℕ} {C : Set (Fin n → ℂ)}
    (hC : SchurOrderedChamber C) (Q : Fin m → Matrix.unitaryGroup (Fin n) ℂ)
    (P : Fin m → Set (Matrix (Fin n) (Fin n) ℂ))
    (hP : Pairwise (fun i j => Disjoint (P i) (P j))) :
    Pairwise (fun i j => Disjoint
      (schurExponentialCoordinateMap (Q i) '' (schurAngularPatch (Q i) (P i) ×ˢ schurChamberUpperDomain C))
      (schurExponentialCoordinateMap (Q j) '' (schurAngularPatch (Q j) (P j) ×ˢ schurChamberUpperDomain C))) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro y ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  have hf := schur_coordinate_chamber_flag_eq hC (Q i) (Q j) p q hp.2 hq.2 he.symm
  rw [schurChartFrame_flag, schurChartFrame_flag] at hf
  have hq' : schurConjugationHomeomorph (Q i) (schurFlagSlice p.1) ∈ P j := hf.symm ▸ hq.1.2
  exact Set.disjoint_left.mp (hP hij) hp.1.2 hq'

private theorem upper_reconstruct {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular) :
    schurUpperOfCoordinates (schurUpperCoordinates T) = T := by
  ext i j
  by_cases hij : i ≤ j
  · rw [schurUpperOfCoordinates_apply, dite_eq_left hij]
    rfl
  · rw [hT (lt_of_not_ge hij)]
    simp [schurUpperOfCoordinates_apply, hij]

private theorem phase_conjugate_upper {n : ℕ} (d : Fin n → ℂ)
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular) :
    (Matrix.diagonal d * T * star (Matrix.diagonal d)).IsUpperTriangular := by
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  exact ((Matrix.blockTriangular_diagonal d).mul hT).mul (Matrix.blockTriangular_diagonal _)

private theorem phase_conjugate_diagonal {n : ℕ} (d : Fin n → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (T : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (Matrix.diagonal d * T * star (Matrix.diagonal d)) i i = T i i := by
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change d i * T i i * star (d i) = T i i
  have hi : d i * star (d i) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd i]
    norm_num
  calc
    _ = T i i * (d i * star (d i)) := by ring
    _ = _ := by rw [hi, mul_one]

/-- Every simple-spectrum matrix is covered by the finite chamber chart images,
provided the flag pieces cover the orbit and lie in the stated slice patches. -/
theorem simple_mem_schur_chart_images {n m : ℕ} {C : Set (Fin n → ℂ)}
    (hC : SchurOrderedChamber C) (Q : Fin m → Matrix.unitaryGroup (Fin n) ℂ)
    (P : Fin m → Set (Matrix (Fin n) (Fin n) ℂ))
    (hsub : ∀ i, P i ⊆ schurFlagPatch (Q i))
    (hcover : ⋃ i, P i = Set.range (@schurFlag n))
    (z : SchurCoordinates n) (hz : (schurMatrixCoordinates.symm z).charpoly.roots.Nodup) :
    z ∈ ⋃ i, schurExponentialCoordinateMap (Q i) ''
      (schurAngularPatch (Q i) (P i) ×ˢ schurChamberUpperDomain C) := by
  let A := schurMatrixCoordinates.symm z
  obtain ⟨a, ha, hpoly⟩ := hC.available A hz
  obtain ⟨s, hs⟩ := exists_unitarySchurCertificate_of_charpoly_eq_prod A a hpoly
  have hflag : schurFlag s.unitary ∈ ⋃ i, P i := by rw [hcover]; exact ⟨s.unitary, rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hflag
  have hpatch : schurFlag s.unitary ∈ schurFlagPatch (Q i) ∩ Set.range (@schurFlag n) :=
    ⟨hsub i hi, ⟨s.unitary, rfl⟩⟩
  rw [schurFlagPatch_inter_orbit] at hpatch
  obtain ⟨B, ⟨x, hx, rfl⟩, hxs⟩ := hpatch
  have hframe : schurFlag (schurChartFrame (Q i) x) = schurFlag s.unitary :=
    (schurChartFrame_flag _ _).trans hxs
  obtain ⟨d, hd, hsd⟩ := (schurFlag_eq_iff_phase _ _).mp hframe
  let T := Matrix.diagonal d * s.triangular * star (Matrix.diagonal d)
  have hT : T.IsUpperTriangular := phase_conjugate_upper d s.triangular s.isUpperTriangular
  let u := schurUpperCoordinates T
  have hu : schurUpperOfCoordinates u = T := upper_reconstruct T hT
  have hdiag : (fun j => schurUpperOfCoordinates u j j) = a := by
    funext j
    rw [hu]
    exact (phase_conjugate_diagonal d hd s.triangular j).trans (hs j)
  have hA : A = schurConjugationHomeomorph (schurChartFrame (Q i) x) T := by
    calc
      _ = (s.unitary : Matrix (Fin n) (Fin n) ℂ) * s.triangular * star (s.unitary : Matrix (Fin n) (Fin n) ℂ) := s.reconstruct
      _ = _ := by
        change (s.unitary : Matrix (Fin n) (Fin n) ℂ) * s.triangular * star (s.unitary : Matrix (Fin n) (Fin n) ℂ) =
          (schurChartFrame (Q i) x : Matrix (Fin n) (Fin n) ℂ) *
            (Matrix.diagonal d * s.triangular * star (Matrix.diagonal d)) * star (schurChartFrame (Q i) x : Matrix (Fin n) (Fin n) ℂ)
        rw [hsd, star_mul]
        simp only [Matrix.mul_assoc]
  apply Set.mem_iUnion.mpr
  have hxi : schurConjugationHomeomorph (Q i) (schurFlagSlice x) ∈ P i := by rw [hxs]; exact hi
  refine ⟨i, (x,u), ⟨⟨hx, hxi⟩, ?_⟩, ?_⟩
  · change (fun j => schurUpperOfCoordinates u j j) ∈ C
    rw [hdiag]
    exact ha
  · rw [schurExponentialCoordinateMap_eq_frame, hu, ← hA]
    exact schurMatrixCoordinates.apply_symm_apply z

/-- Chamber images contain only simple-spectrum matrices. -/
theorem schur_chart_image_subset_simple {n : ℕ} {C : Set (Fin n → ℂ)}
    (hC : SchurOrderedChamber C) (Q : Matrix.unitaryGroup (Fin n) ℂ)
    (P : Set (Matrix (Fin n) (Fin n) ℂ)) :
    schurExponentialCoordinateMap Q '' (schurAngularPatch Q P ×ˢ schurChamberUpperDomain C) ⊆
      {z | (schurMatrixCoordinates.symm z).charpoly.roots.Nodup} := by
  rintro z ⟨p, hp, rfl⟩
  change (schurMatrixCoordinates.symm (schurExponentialCoordinateMap Q p)).charpoly.roots.Nodup
  rw [(schurCoordinateCertificate Q p).roots_eq]
  exact Finset.univ.nodup.map (hC.injective _ hp.2)

/-- Actual chamber chart images are Borel sets in the split matrix coordinates. -/
theorem measurableSet_schur_chart_image {n : ℕ} {C : Set (Fin n → ℂ)}
    (hC : SchurOrderedChamber C) (Q : Matrix.unitaryGroup (Fin n) ℂ)
    (P : Set (Matrix (Fin n) (Fin n) ℂ)) (hP : MeasurableSet P) :
    MeasurableSet (schurExponentialCoordinateMap Q ''
      (schurAngularPatch Q P ×ˢ schurChamberUpperDomain C)) := by
  have hd := (measurableSet_schurAngularPatch Q P hP).prod (measurableSet_schurChamberUpperDomain hC.measurable)
  have he := measurableEmbedding_schurExponentialCoordinateMap Q hd
    (injOn_schurExponentialCoordinateMap_chamber hC Q P)
  convert he.measurableSet_range using 1
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.val, p.property, rfl⟩

/-- A finite actual atlas of measurable angular domains times one diagonal chamber.
All images are disjoint Borel sets and cover precisely the simple-spectrum matrices. -/
structure FiniteSchurChamberAtlas {n : ℕ} (C : Set (Fin n → ℂ)) where
  count : ℕ
  frames : Fin count → Matrix.unitaryGroup (Fin n) ℂ
  angular : Fin count → Set (SchurLowerIndex n → ℂ)
  angular_measurable : ∀ i, MeasurableSet (angular i)
  angular_subset_slice : ∀ i, angular i ⊆ schurFlagSliceNeighborhood n
  domain_measurable : ∀ i, MeasurableSet (angular i ×ˢ schurChamberUpperDomain C)
  image_injective : ∀ i, Set.InjOn (schurExponentialCoordinateMap (frames i))
    (angular i ×ˢ schurChamberUpperDomain C)
  image_measurable : ∀ i, MeasurableSet (schurExponentialCoordinateMap (frames i) ''
    (angular i ×ˢ schurChamberUpperDomain C))
  images_disjoint : Pairwise (fun i j => Disjoint
    (schurExponentialCoordinateMap (frames i) '' (angular i ×ˢ schurChamberUpperDomain C))
    (schurExponentialCoordinateMap (frames j) '' (angular j ×ˢ schurChamberUpperDomain C)))
  images_cover : (⋃ i, schurExponentialCoordinateMap (frames i) ''
    (angular i ×ˢ schurChamberUpperDomain C)) =
      {z | (schurMatrixCoordinates.symm z).charpoly.roots.Nodup}

/-- The finite disjoint atlas is derived from the actual compact flag partition;
its only ordering inputs are the displayed chamber hypotheses. -/
theorem exists_finiteSchurChamberAtlas {n : ℕ} {C : Set (Fin n → ℂ)}
    (hC : SchurOrderedChamber C) : Nonempty (FiniteSchurChamberAtlas C) := by
  obtain ⟨m, Q, P, hP, hdisj, hsub, hcover⟩ := exists_finite_borel_schurFlag_partition n
  refine ⟨{
    count := m
    frames := Q
    angular := fun i => schurAngularPatch (Q i) (P i)
    angular_measurable := fun i => measurableSet_schurAngularPatch (Q i) (P i) (hP i)
    angular_subset_slice := fun _ _ hx => hx.1
    domain_measurable := fun i => (measurableSet_schurAngularPatch (Q i) (P i) (hP i)).prod
      (measurableSet_schurChamberUpperDomain hC.measurable)
    image_injective := fun i => injOn_schurExponentialCoordinateMap_chamber hC (Q i) (P i)
    image_measurable := fun i => measurableSet_schur_chart_image hC (Q i) (P i) (hP i)
    images_disjoint := pairwise_disjoint_schur_chart_images hC Q P hdisj
    images_cover := ?_ }⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact schur_chart_image_subset_simple hC (Q i) (P i) hi
  · intro hz
    exact simple_mem_schur_chart_images hC Q P hsub hcover z hz

/-- Each chart restriction of the finite atlas is an actual measurable embedding. -/
theorem FiniteSchurChamberAtlas.measurableEmbedding {n : ℕ} {C : Set (Fin n → ℂ)}
    (atlas : FiniteSchurChamberAtlas C) (i : Fin atlas.count) :
    MeasurableEmbedding ((atlas.angular i ×ˢ schurChamberUpperDomain C).domRestrict
      (schurExponentialCoordinateMap (atlas.frames i))) :=
  measurableEmbedding_schurExponentialCoordinateMap _ (atlas.domain_measurable i) (atlas.image_injective i)

end HeatFlow
