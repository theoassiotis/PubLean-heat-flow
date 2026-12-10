module

public import HeatFlow.SchurLocalChart
public import HeatFlow.SchurOrdering
public import OV.UnitaryHaar
public import Mathlib.Order.Disjointed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The compact flag orbit and local exponential slices for Schur frames. -/

@[expose] public section
noncomputable section
open Matrix Set
open scoped Matrix.Norms.L2Operator Topology
namespace HeatFlow

/-- A Hermitian anchor with distinct integer labels. Its unitary orbit models flags. -/
def schurFlagAnchor (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (i.val : ℂ))

theorem schurFlagAnchor_upper (n : ℕ) : (schurFlagAnchor n).IsUpperTriangular := by
  intro i j hij
  exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)

theorem schurFlagAnchor_diagonal_injective (n : ℕ) :
    Function.Injective (fun i => schurFlagAnchor n i i) := by
  intro i j hij
  simp only [schurFlagAnchor, Matrix.diagonal_apply_eq] at hij
  apply Fin.ext
  exact_mod_cast hij

/-- The actual unitary flag map. -/
def schurFlag {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (U : Matrix (Fin n) (Fin n) ℂ) * schurFlagAnchor n * star (U : Matrix (Fin n) (Fin n) ℂ)

theorem continuous_schurFlag (n : ℕ) : Continuous (@schurFlag n) := by
  unfold schurFlag
  fun_prop

/-- The flag orbit is an actual compact subset of the matrix space. -/
theorem isCompact_range_schurFlag (n : ℕ) : IsCompact (Set.range (@schurFlag n)) :=
  isCompact_range (continuous_schurFlag n)

private theorem diagonal_phase_conjugate_anchor {n : ℕ} (d : Fin n → ℂ)
    (hd : ∀ i, ‖d i‖ = 1) :
    Matrix.diagonal d * schurFlagAnchor n * star (Matrix.diagonal d) = schurFlagAnchor n := by
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    schurFlagAnchor, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have hi : d i * star (d i) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd i]
    norm_num
  change d i * (i.val : ℂ) * star (d i) = (i.val : ℂ)
  calc
    _ = (i.val : ℂ) * (d i * star (d i)) := by ring
    _ = _ := by rw [hi, mul_one]

/-- Equality of anchor flags is exactly right multiplication by diagonal unitary phases. -/
theorem schurFlag_eq_iff_phase {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    schurFlag U = schurFlag V ↔
      ∃ d : Fin n → ℂ, (∀ i, ‖d i‖ = 1) ∧
        (V : Matrix (Fin n) (Fin n) ℂ) = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d := by
  constructor
  · intro h
    let s : UnitarySchurCertificate (schurFlag U) :=
      ⟨U, schurFlagAnchor n, schurFlagAnchor_upper n, rfl⟩
    let t : UnitarySchurCertificate (schurFlag U) :=
      ⟨V, schurFlagAnchor n, schurFlagAnchor_upper n, h⟩
    obtain ⟨d, hd, hUV, _⟩ := s.phase_unique t (fun _ => rfl) (schurFlagAnchor_diagonal_injective n)
    exact ⟨d, hd, hUV⟩
  · rintro ⟨d, hd, hV⟩
    unfold schurFlag
    rw [hV, star_mul]
    calc
      _ = (U : Matrix (Fin n) (Fin n) ℂ) * schurFlagAnchor n * star (U : Matrix (Fin n) (Fin n) ℂ) := rfl
      _ = _ := by
        conv_lhs => arg 1; arg 2; rw [← diagonal_phase_conjugate_anchor d hd]
        simp only [Matrix.mul_assoc]

/-- Lower exponential coordinates for the flag slice. -/
def schurFlagSlice {n : ℕ} (x : SchurLowerIndex n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  schurFlag (schurExponentialFrame x)

theorem schurFlagSlice_eq_chart {n : ℕ} (x : SchurLowerIndex n → ℂ) :
    schurFlagSlice x = schurLocalExponentialChart (schurFlagAnchor n)
      (schurFlagAnchor_upper n) (schurFlagAnchor_diagonal_injective n) (x, 0) := by
  rw [schurLocalExponentialChart_apply, schurExponentialPerturbation_eq_unitary]
  simp only [map_zero, add_zero]
  rfl

/-- An open zero-neighborhood on which the lower exponential flag slice is injective. -/
def schurFlagSliceSource (n : ℕ) : Set (SchurLowerIndex n → ℂ) :=
  (fun x => (x, (0 : SchurUpperIndex n → ℂ))) ⁻¹'
    (schurLocalExponentialChart (schurFlagAnchor n) (schurFlagAnchor_upper n)
      (schurFlagAnchor_diagonal_injective n)).source

theorem isOpen_schurFlagSliceSource (n : ℕ) : IsOpen (schurFlagSliceSource n) :=
  (schurLocalExponentialChart _ _ _).open_source.preimage (continuous_id.prodMk continuous_const)

theorem zero_mem_schurFlagSliceSource (n : ℕ) : (0 : SchurLowerIndex n → ℂ) ∈ schurFlagSliceSource n :=
  zero_mem_schurLocalExponentialChart_source _ _ _

theorem schurFlagSlice_injOn (n : ℕ) : Set.InjOn (@schurFlagSlice n) (schurFlagSliceSource n) := by
  intro x hx y hy hxy
  have h := (schurLocalExponentialChart (schurFlagAnchor n) (schurFlagAnchor_upper n)
    (schurFlagAnchor_diagonal_injective n)).injOn hx hy
  have hp := h ((schurFlagSlice_eq_chart x).symm.trans (hxy.trans (schurFlagSlice_eq_chart y)))
  exact congrArg Prod.fst hp

private theorem hermitian_upper_eq_diagonal {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hh : T.IsHermitian) (ht : T.IsUpperTriangular) :
    T = Matrix.diagonal (fun i => T i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    rcases lt_or_gt_of_ne hij with h | h
    · have he := hh.apply i j
      rw [ht h, star_zero] at he
      exact he.symm
    · exact ht h

private theorem nat_labels_eq_of_norm_sub_lt_half {n : ℕ} (i j : Fin n)
    (h : ‖(j.val : ℂ) - (i.val : ℂ)‖ < (1/2 : ℝ)) : j = i := by
  have ha : |(j.val : ℝ) - (i.val : ℝ)| < (1/2 : ℝ) := by
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h
  have hb := abs_lt.mp ha
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith
  · have hc : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    linarith

/-- An anchor-orbit point whose upper Schur coordinates move each integer label
by less than one half has zero upper perturbation. This is the local slice criterion. -/
theorem schur_upper_coordinates_zero_of_flag_mem {n : ℕ} (p : SchurCoordinates n)
    (hsmall : ∀ i, ‖schurUpperOfCoordinates p.2 i i‖ < (1/2 : ℝ))
    (hflag : schurExponentialPerturbation (schurFlagAnchor n) p ∈ Set.range (@schurFlag n)) :
    p.2 = 0 := by
  let D := schurFlagAnchor n
  let H := schurUpperOfCoordinates p.2
  let T := D + H
  let U := schurExponentialFrame p.1
  let y := schurExponentialPerturbation D p
  have hy : y = (U : Matrix (Fin n) (Fin n) ℂ) * T * star (U : Matrix (Fin n) (Fin n) ℂ) :=
    schurExponentialPerturbation_eq_unitary D p
  obtain ⟨V, hV⟩ := hflag
  have hT : T.IsUpperTriangular := (schurFlagAnchor_upper n).add (schurUpperOfCoordinates_isUpperTriangular p.2)
  let s : UnitarySchurCertificate y := ⟨U, T, hT, hy⟩
  let t : UnitarySchurCertificate y := ⟨V, D, schurFlagAnchor_upper n, hV.symm⟩
  have hD : D.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [D, schurFlagAnchor]
    · simp [D, schurFlagAnchor, hij, Ne.symm hij]
  have hVy : schurFlag V = y := hV
  have hyv : y.IsHermitian := by
    rw [← hVy]
    exact Matrix.isHermitian_mul_mul_conjTranspose _ hD
  have hconj : star (U : Matrix (Fin n) (Fin n) ℂ) * y * U = T := s.conjugate_eq
  have hTh : T.IsHermitian := by
    rw [← hconj]
    exact Matrix.isHermitian_conjTranspose_mul_mul _ hyv
  have hTdiag := hermitian_upper_eq_diagonal T hTh hT
  have he (i : Fin n) : T i i = D i i := by
    have hm : T i i ∈ y.charpoly.roots := by
      rw [s.roots_eq]
      simp [s]
    rw [t.roots_eq] at hm
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
    change D j j = T i i at hj
    have hTi : T i i = (i.val : ℂ) + H i i := by simp [T, D, schurFlagAnchor]
    have hH : H i i = (j.val : ℂ) - (i.val : ℂ) := by
      have hj' : (j.val : ℂ) = T i i := by simpa [D, schurFlagAnchor] using hj
      rw [hTi] at hj'
      exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hj'.symm)
    have hji : j = i := nat_labels_eq_of_norm_sub_lt_half i j (hH ▸ hsmall i)
    simpa only [hji] using hj.symm
  have hTD : T = D := by
    rw [hTdiag]
    change Matrix.diagonal (fun i => T i i) = Matrix.diagonal (fun i => (i.val : ℂ))
    congr 1
    funext i
    simpa [D, schurFlagAnchor] using he i
  have hHz : H = 0 := by
    apply add_left_cancel (a := D)
    simpa only [T, add_zero] using hTD
  have hc := congrArg schurUpperCoordinates hHz
  simpa only [H, schurUpperCoordinates_upper, map_zero] using hc

/-- The full local chart source shrunk to keep each diagonal label within one half. -/
def schurFlagChartSource (n : ℕ) : Set (SchurCoordinates n) :=
  (schurLocalExponentialChart (schurFlagAnchor n) (schurFlagAnchor_upper n)
    (schurFlagAnchor_diagonal_injective n)).source ∩
      {p | ∀ i, ‖schurUpperOfCoordinates p.2 i i‖ < (1/2 : ℝ)}

theorem isOpen_schurFlagChartSource (n : ℕ) : IsOpen (schurFlagChartSource n) := by
  apply (schurLocalExponentialChart _ _ _).open_source.inter
  have hc (i : Fin n) : Continuous (fun p : SchurCoordinates n => ‖schurUpperOfCoordinates p.2 i i‖) := by
    change Continuous (fun p : SchurCoordinates n => ‖schurUpperOfCoordinatesCLM p.2 i i‖)
    fun_prop
  simpa only [Set.ofPred_forall] using
    (isOpen_iInter_of_finite (fun i => isOpen_lt (hc i) (continuous_const : Continuous (fun _ : SchurCoordinates n => (1/2 : ℝ)))))

theorem zero_mem_schurFlagChartSource (n : ℕ) : (0 : SchurCoordinates n) ∈ schurFlagChartSource n := by
  refine ⟨zero_mem_schurLocalExponentialChart_source _ _ _, ?_⟩
  intro i
  simp

/-- The small lower slice neighborhood used for relatively open flag patches. -/
def schurFlagSliceNeighborhood (n : ℕ) : Set (SchurLowerIndex n → ℂ) :=
  (fun x => (x, (0 : SchurUpperIndex n → ℂ))) ⁻¹' schurFlagChartSource n

theorem isOpen_schurFlagSliceNeighborhood (n : ℕ) : IsOpen (schurFlagSliceNeighborhood n) :=
  (isOpen_schurFlagChartSource n).preimage (continuous_id.prodMk continuous_const)

theorem zero_mem_schurFlagSliceNeighborhood (n : ℕ) : (0 : SchurLowerIndex n → ℂ) ∈ schurFlagSliceNeighborhood n :=
  zero_mem_schurFlagChartSource n

/-- The ambient open chart image whose intersection with the flag orbit is the slice image. -/
def schurFlagChartTarget (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  (schurLocalExponentialChart (schurFlagAnchor n) (schurFlagAnchor_upper n)
    (schurFlagAnchor_diagonal_injective n)) '' schurFlagChartSource n

theorem isOpen_schurFlagChartTarget (n : ℕ) : IsOpen (schurFlagChartTarget n) :=
  (schurLocalExponentialChart _ _ _).isOpen_image_of_subset_source
    (isOpen_schurFlagChartSource n) (fun _ h => h.1)

theorem anchor_mem_schurFlagChartTarget (n : ℕ) : schurFlagAnchor n ∈ schurFlagChartTarget n := by
  refine ⟨0, zero_mem_schurFlagChartSource n, ?_⟩
  simp

/-- The slice image is a relatively open neighborhood of the anchor flag. -/
theorem schurFlagSlice_image_eq_target_inter_orbit (n : ℕ) :
    schurFlagSlice '' schurFlagSliceNeighborhood n =
      schurFlagChartTarget n ∩ Set.range (@schurFlag n) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨(x,0), hx, (schurFlagSlice_eq_chart x).symm⟩, ?_⟩
    exact ⟨schurExponentialFrame x, rfl⟩
  · rintro ⟨⟨p, hp, hy⟩, hflag⟩
    have hflag' : schurExponentialPerturbation (schurFlagAnchor n) p ∈ Set.range (@schurFlag n) := by
      rw [← schurLocalExponentialChart_apply (schurFlagAnchor n) (schurFlagAnchor_upper n) (schurFlagAnchor_diagonal_injective n)]
      exact hy ▸ hflag
    have hz := schur_upper_coordinates_zero_of_flag_mem p hp.2 hflag'
    have he : (p.1, (0 : SchurUpperIndex n → ℂ)) = p := by rw [← hz]
    refine ⟨p.1, ?_, ?_⟩
    · change (p.1, (0 : SchurUpperIndex n → ℂ)) ∈ schurFlagChartSource n
      rw [he]
      exact hp
    · rw [schurFlagSlice_eq_chart, he]
      exact hy

theorem isOpen_flag_subtype_slice_image (n : ℕ) :
    IsOpen ((fun y : Set.range (@schurFlag n) => (y.val : Matrix (Fin n) (Fin n) ℂ)) ⁻¹'
      (schurFlagSlice '' schurFlagSliceNeighborhood n)) := by
  have he : (fun y : Set.range (@schurFlag n) => (y.val : Matrix (Fin n) (Fin n) ℂ)) ⁻¹'
      (schurFlagSlice '' schurFlagSliceNeighborhood n) =
    (fun y : Set.range (@schurFlag n) => (y.val : Matrix (Fin n) (Fin n) ℂ)) ⁻¹' schurFlagChartTarget n := by
    ext y
    rw [schurFlagSlice_image_eq_target_inter_orbit]
    exact and_iff_left y.property
  rw [he]
  exact (isOpen_schurFlagChartTarget n).preimage continuous_subtype_val

/-- Unitary conjugation as an actual ambient homeomorphism. -/
def schurConjugationHomeomorph {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₜ Matrix (Fin n) (Fin n) ℂ where
  toFun A := (U : Matrix (Fin n) (Fin n) ℂ) * A * star (U : Matrix (Fin n) (Fin n) ℂ)
  invFun A := star (U : Matrix (Fin n) (Fin n) ℂ) * A * U
  left_inv A := by
    have hU := Unitary.coe_star_mul_self U
    calc
      _ = (star (U : Matrix (Fin n) (Fin n) ℂ) * U) * A *
        (star (U : Matrix (Fin n) (Fin n) ℂ) * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp
  right_inv A := by
    have hU : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U
    calc
      _ = ((U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ)) * A *
        ((U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem schurConjugationHomeomorph_flag {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    schurConjugationHomeomorph U (schurFlag V) = schurFlag (U*V) := by
  change (U : Matrix (Fin n) (Fin n) ℂ) * schurFlag V * star (U : Matrix (Fin n) (Fin n) ℂ) = schurFlag (U*V)
  simp only [schurFlag, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

theorem schurConjugationHomeomorph_mem_orbit_iff {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    schurConjugationHomeomorph U A ∈ Set.range (@schurFlag n) ↔ A ∈ Set.range (@schurFlag n) := by
  constructor
  · rintro ⟨V, hV⟩
    refine ⟨star U * V, ?_⟩
    have hh := congrArg (schurConjugationHomeomorph U).symm hV
    rw [Homeomorph.symm_apply_apply] at hh
    calc
      _ = (schurConjugationHomeomorph U).symm (schurFlag V) := by
        change schurFlag (star U * V) = star (U : Matrix (Fin n) (Fin n) ℂ) * schurFlag V * U
        simp only [schurFlag, Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, Matrix.mul_assoc]
      _ = A := hh
  · rintro ⟨V, rfl⟩
    exact ⟨U*V, (schurConjugationHomeomorph_flag U V).symm⟩

/-- Ambient open translates whose intersections with the orbit are actual slice patches. -/
def schurFlagPatch {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  schurConjugationHomeomorph U '' schurFlagChartTarget n

theorem isOpen_schurFlagPatch {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : IsOpen (schurFlagPatch U) :=
  (schurConjugationHomeomorph U).isOpenMap _ (isOpen_schurFlagChartTarget n)

theorem schurFlag_mem_patch {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : schurFlag U ∈ schurFlagPatch U :=
  ⟨schurFlagAnchor n, anchor_mem_schurFlagChartTarget n, rfl⟩

theorem schurFlagPatch_inter_orbit {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    schurFlagPatch U ∩ Set.range (@schurFlag n) =
      schurConjugationHomeomorph U '' (schurFlagSlice '' schurFlagSliceNeighborhood n) := by
  rw [schurFlagSlice_image_eq_target_inter_orbit]
  ext A
  constructor
  · rintro ⟨⟨B, hB, rfl⟩, hA⟩
    exact ⟨B, ⟨hB, (schurConjugationHomeomorph_mem_orbit_iff U B).mp hA⟩, rfl⟩
  · rintro ⟨B, ⟨hB, hflag⟩, rfl⟩
    exact ⟨⟨B, hB, rfl⟩, (schurConjugationHomeomorph_mem_orbit_iff U B).mpr hflag⟩

/-- The compact flag orbit has a finite cover by actual translated exponential slice patches. -/
theorem exists_finite_schurFlagPatch_cover (n : ℕ) :
    ∃ F : Finset (Matrix.unitaryGroup (Fin n) ℂ),
      Set.range (@schurFlag n) ⊆ ⋃ U ∈ F, schurFlagPatch U := by
  classical
  apply (isCompact_range_schurFlag n).elim_finite_subcover schurFlagPatch isOpen_schurFlagPatch
  rintro A ⟨U, rfl⟩
  exact Set.mem_iUnion.mpr ⟨U, schurFlag_mem_patch U⟩

/-- A finite indexed version of the actual slice-patch cover. -/
theorem exists_fin_schurFlagPatch_cover (n : ℕ) :
    ∃ (m : ℕ) (frames : Fin m → Matrix.unitaryGroup (Fin n) ℂ),
      Set.range (@schurFlag n) ⊆ ⋃ i, schurFlagPatch (frames i) := by
  classical
  obtain ⟨F, hF⟩ := exists_finite_schurFlagPatch_cover n
  let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  refine ⟨F.card, fun i => (e i).val, ?_⟩
  intro A hA
  obtain ⟨U, hU⟩ := Set.mem_iUnion.mp (hF hA)
  obtain ⟨hUF, hAU⟩ := Set.mem_iUnion.mp hU
  apply Set.mem_iUnion.mpr
  refine ⟨e.symm ⟨U, hUF⟩, ?_⟩
  simpa only [Equiv.apply_symm_apply] using hAU

/-- Borel disjoint pieces subordinate to an indexed finite flag-patch cover. -/
def schurFlagPatchPartition {n m : ℕ} (frames : Fin m → Matrix.unitaryGroup (Fin n) ℂ)
    (i : Fin m) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  Set.range (@schurFlag n) ∩ disjointed (fun j => schurFlagPatch (frames j)) i

theorem measurableSet_schurFlagPatchPartition {n m : ℕ}
    (frames : Fin m → Matrix.unitaryGroup (Fin n) ℂ) (i : Fin m) :
    MeasurableSet (schurFlagPatchPartition frames i) := by
  apply (isCompact_range_schurFlag n).isClosed.measurableSet.inter
  rw [disjointed_eq_inter_compl]
  apply (isOpen_schurFlagPatch (frames i)).measurableSet.inter
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  exact (isOpen_schurFlagPatch (frames j)).measurableSet.compl

theorem pairwise_disjoint_schurFlagPatchPartition {n m : ℕ}
    (frames : Fin m → Matrix.unitaryGroup (Fin n) ℂ) :
    Pairwise (fun i j => Disjoint (schurFlagPatchPartition frames i) (schurFlagPatchPartition frames j)) := by
  intro i j hij
  exact (disjoint_disjointed (fun k => schurFlagPatch (frames k)) hij).mono
    Set.inter_subset_right Set.inter_subset_right

theorem schurFlagPatchPartition_subset_patch {n m : ℕ}
    (frames : Fin m → Matrix.unitaryGroup (Fin n) ℂ) (i : Fin m) :
    schurFlagPatchPartition frames i ⊆ schurFlagPatch (frames i) :=
  Set.inter_subset_right.trans (disjointed_subset _ _)

theorem iUnion_schurFlagPatchPartition {n m : ℕ}
    (frames : Fin m → Matrix.unitaryGroup (Fin n) ℂ)
    (hcover : Set.range (@schurFlag n) ⊆ ⋃ i, schurFlagPatch (frames i)) :
    ⋃ i, schurFlagPatchPartition frames i = Set.range (@schurFlag n) := by
  simp only [schurFlagPatchPartition, ← Set.inter_iUnion, iUnion_disjointed]
  exact Set.inter_eq_left.mpr hcover

/-- A finite Borel partition of the compact flag orbit, each piece contained in
one translated exponential slice patch. No Jacobian or integration formula is asserted. -/
theorem exists_finite_borel_schurFlag_partition (n : ℕ) :
    ∃ (m : ℕ) (frames : Fin m → Matrix.unitaryGroup (Fin n) ℂ)
      (pieces : Fin m → Set (Matrix (Fin n) (Fin n) ℂ)),
      (∀ i, MeasurableSet (pieces i)) ∧
      Pairwise (fun i j => Disjoint (pieces i) (pieces j)) ∧
      (∀ i, pieces i ⊆ schurFlagPatch (frames i)) ∧
      ⋃ i, pieces i = Set.range (@schurFlag n) := by
  obtain ⟨m, frames, hcover⟩ := exists_fin_schurFlagPatch_cover n
  exact ⟨m, frames, schurFlagPatchPartition frames,
    measurableSet_schurFlagPatchPartition frames, pairwise_disjoint_schurFlagPatchPartition frames,
    schurFlagPatchPartition_subset_patch frames, iUnion_schurFlagPatchPartition frames hcover⟩

end HeatFlow
