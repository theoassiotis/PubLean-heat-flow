module

public import HeatFlow.GUERegularizedDeterminant
public import OV.HermitianQuadraticEnergy
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Sharp Hilbert--Schmidt control of Hermitian spectral traces by eigenbasis overlap. -/

@[expose] public section
noncomputable section
open Matrix Finset MeasureTheory
open scoped NNReal
open OV.MatrixModel

namespace HeatFlow

/-- The squared Hilbert--Schmidt norm, written without any ambient matrix-norm convention. -/
def matrixHSEnergy {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (M i j)

theorem matrixHSEnergy_eq_norm_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matrixHSEnergy M = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  simp only [matrixHSEnergy, Complex.normSq_eq_norm_sq]

private theorem matrixHSEnergy_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matrixHSEnergy M = (M * star M).trace.re := by
  simp only [matrixHSEnergy, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_conj]

private theorem matrixHSEnergy_unitary_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    matrixHSEnergy ((U : Matrix (Fin n) (Fin n) ℂ) * M * (V : Matrix (Fin n) (Fin n) ℂ)) = matrixHSEnergy M := by
  have hV : (V : Matrix (Fin n) (Fin n) ℂ) * star (V : Matrix (Fin n) (Fin n) ℂ) = 1 := by simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self V
  have hU : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := Unitary.coe_star_mul_self U
  have hp : ((U : Matrix (Fin n) (Fin n) ℂ) * M * (V : Matrix (Fin n) (Fin n) ℂ)) *
      star ((U : Matrix (Fin n) (Fin n) ℂ) * M * (V : Matrix (Fin n) (Fin n) ℂ)) =
      (U : Matrix (Fin n) (Fin n) ℂ) * (M * star M) * star (U : Matrix (Fin n) (Fin n) ℂ) := by
    calc
      _ = (U : Matrix (Fin n) (Fin n) ℂ) * M *
          ((V : Matrix (Fin n) (Fin n) ℂ) * star (V : Matrix (Fin n) (Fin n) ℂ)) * star M * star (U : Matrix (Fin n) (Fin n) ℂ) := by
        simp only [star_mul, Matrix.mul_assoc]
      _ = _ := by rw [hV]; simp [Matrix.mul_assoc]
  rw [matrixHSEnergy_trace, matrixHSEnergy_trace, hp, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

private theorem unitary_normSq_row {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    (∑ j, Complex.normSq ((U : Matrix (Fin n) (Fin n) ℂ) i j)) = 1 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re)
    (Unitary.coe_mul_star_self U)
  simpa only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_conj,
    Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h

private theorem unitary_normSq_col {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (j : Fin n) :
    (∑ i, Complex.normSq ((U : Matrix (Fin n) (Fin n) ℂ) i j)) = 1 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M j j).re)
    (Unitary.coe_star_mul_self U)
  simpa only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h

private theorem overlap_energy {n : ℕ} (A B : Hermitian n) :
    let U := star A.property.eigenvectorUnitary * B.property.eigenvectorUnitary
    (∑ i, ∑ j, Complex.normSq ((U : Matrix (Fin n) (Fin n) ℂ) i j) *
      (A.property.eigenvalues i - B.property.eigenvalues j) ^ 2) = matrixHSEnergy (A.val - B.val) := by
  intro U
  let VA := A.property.eigenvectorUnitary
  let VB := B.property.eigenvectorUnitary
  let DA : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (A.property.eigenvalues i : ℂ))
  let DB : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (B.property.eigenvalues i : ℂ))
  have hA : A.val = (VA : Matrix (Fin n) (Fin n) ℂ) * DA * star (VA : Matrix (Fin n) (Fin n) ℂ) := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using A.property.spectral_theorem
  have hB : B.val = (VB : Matrix (Fin n) (Fin n) ℂ) * DB * star (VB : Matrix (Fin n) (Fin n) ℂ) := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using B.property.spectral_theorem
  have hVA : star (VA : Matrix (Fin n) (Fin n) ℂ) * (VA : Matrix (Fin n) (Fin n) ℂ) = 1 := Unitary.coe_star_mul_self VA
  have hVB : star (VB : Matrix (Fin n) (Fin n) ℂ) * (VB : Matrix (Fin n) (Fin n) ℂ) = 1 := Unitary.coe_star_mul_self VB
  have hleft : star (VA : Matrix (Fin n) (Fin n) ℂ) * A.val * (VB : Matrix (Fin n) (Fin n) ℂ) =
      DA * (U : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hA]
    calc
      _ = (star (VA : Matrix (Fin n) (Fin n) ℂ) * (VA : Matrix (Fin n) (Fin n) ℂ)) * DA *
          (star (VA : Matrix (Fin n) (Fin n) ℂ) * (VB : Matrix (Fin n) (Fin n) ℂ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVA]; simp [U, VA, VB]
  have hright : star (VA : Matrix (Fin n) (Fin n) ℂ) * B.val * (VB : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * DB := by
    rw [hB]
    calc
      _ = (star (VA : Matrix (Fin n) (Fin n) ℂ) * (VB : Matrix (Fin n) (Fin n) ℂ)) * DB *
          (star (VB : Matrix (Fin n) (Fin n) ℂ) * (VB : Matrix (Fin n) (Fin n) ℂ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVB]; simp [U, VA, VB]
  have hD : DA * (U : Matrix (Fin n) (Fin n) ℂ) - (U : Matrix (Fin n) (Fin n) ℂ) * DB =
      star (VA : Matrix (Fin n) (Fin n) ℂ) * (A.val - B.val) * (VB : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hleft, hright]
  have he := matrixHSEnergy_unitary_mul (star VA) VB (A.val - B.val)
  simp only [Unitary.coe_star] at he
  rw [← hD] at he
  rw [← he, matrixHSEnergy]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij : (DA * (U : Matrix (Fin n) (Fin n) ℂ) - (U : Matrix (Fin n) (Fin n) ℂ) * DB) i j =
      ((A.property.eigenvalues i - B.property.eigenvalues j : ℝ) : ℂ) *
        (U : Matrix (Fin n) (Fin n) ℂ) i j := by
    simp only [DA, DB, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Complex.ofReal_sub]
    ring
  rw [hij, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

/-- Sharp trace estimate in squared Hilbert--Schmidt distance. The eigenvalue ordering
is irrelevant: the proof uses the overlap of two orthonormal eigenbases. -/
theorem sum_eigenvalues_lipschitz_sq {n : ℕ} (A B : Hermitian n)
    (L : ℝ≥0) (f : ℝ → ℝ) (hf : LipschitzWith L f) :
    ((∑ i, f (A.property.eigenvalues i)) - ∑ i, f (B.property.eigenvalues i)) ^ 2 ≤
      (n : ℝ) * (L : ℝ) ^ 2 * matrixHSEnergy (A.val - B.val) := by
  let U := star A.property.eigenvectorUnitary * B.property.eigenvectorUnitary
  let w : Fin n → Fin n → ℝ := fun i j => Complex.normSq ((U : Matrix (Fin n) (Fin n) ℂ) i j)
  let d : Fin n → Fin n → ℝ := fun i j => A.property.eigenvalues i - B.property.eigenvalues j
  let e : Fin n → Fin n → ℝ := fun i j => f (A.property.eigenvalues i) - f (B.property.eigenvalues j)
  have hw (i j) : 0 ≤ w i j := Complex.normSq_nonneg _
  have hr (i) : ∑ j, w i j = 1 := unitary_normSq_row U i
  have hc (j) : ∑ i, w i j = 1 := unitary_normSq_col U j
  have he : ∑ i, ∑ j, w i j * e i j =
      (∑ i, f (A.property.eigenvalues i)) - ∑ i, f (B.property.eigenvalues i) := by
    simp only [e, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, hr, one_mul]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, hc, one_mul]
  have hed (i j) : (e i j) ^ 2 ≤ (L : ℝ) ^ 2 * (d i j) ^ 2 := by
    have h := hf.dist_le_mul (A.property.eigenvalues i) (B.property.eigenvalues j)
    simp only [Real.dist_eq] at h
    have h' := mul_self_le_mul_self (abs_nonneg (e i j)) h
    simpa only [← pow_two, mul_pow, sq_abs, e, d] using h'
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s := (Finset.univ : Finset (Fin n × Fin n)))
    (r := fun ij => w ij.1 ij.2 * e ij.1 ij.2)
    (f := fun ij => w ij.1 ij.2)
    (g := fun ij => w ij.1 ij.2 * ((L : ℝ)^2 * (d ij.1 ij.2)^2))
    (fun ij _ => hw ij.1 ij.2)
    (fun ij _ => mul_nonneg (hw ij.1 ij.2) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun ij _ => by
      have h := mul_le_mul_of_nonneg_left (hed ij.1 ij.2) (sq_nonneg (w ij.1 ij.2))
      nlinarith)
  simp only [Fintype.sum_prod_type] at hcs
  have hwSum : ∑ i, ∑ j, w i j = (n : ℝ) := by simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hg : (∑ i, ∑ j, w i j * ((L : ℝ)^2 * (d i j)^2)) =
      (L : ℝ)^2 * matrixHSEnergy (A.val - B.val) := by
    rw [← overlap_energy A B]
    simp only [w, d, U, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, hwSum, hg] at hcs
  exact hcs.trans_eq (by ring)

/-- The ordered OV spectrum and the library spectrum have the same finite trace. -/
theorem sum_eigenvalues_eq_ordered {n : ℕ} (A : Hermitian n) (f : ℝ → ℝ) :
    (∑ i : Fin n, f (A.property.eigenvalues i)) = ∑ i : Fin n, f ((eigenvalues A).x i) := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
  calc
    _ = ∑ i : Fin (Fintype.card (Fin n)), f (A.property.eigenvalues₀ i) := Equiv.sum_comp e _
    _ = _ := (Equiv.sum_comp (finCongr (Fintype.card_fin n).symm)
      (fun i => f (A.property.eigenvalues₀ i))).symm

/-- The exact deterministic trace estimate needed for the regularized GUE statistic. -/
theorem hermitianRegularizedLogTrace_lipschitz_sq {n : ℕ} (A B : Hermitian n)
    (T : ℝ) (z : ℂ) :
    (hermitianRegularizedLogTrace T z A - hermitianRegularizedLogTrace T z B)^2 ≤
      (n : ℝ) * Real.exp (2*T) * matrixHSEnergy (A.val - B.val) := by
  have h := sum_eigenvalues_lipschitz_sq A B
    ⟨Real.exp T, (Real.exp_pos T).le⟩ (regularizedRealLogKernel T z)
    (regularizedRealLogKernel_lipschitz T z)
  change ((∑ i, regularizedRealLogKernel T z (A.property.eigenvalues i)) -
    ∑ i, regularizedRealLogKernel T z (B.property.eigenvalues i))^2 ≤
      (n : ℝ) * (Real.exp T)^2 * matrixHSEnergy (A.val - B.val) at h
  have hexp : (Real.exp T)^2 = Real.exp (2*T) := by
    simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul T 2).symm
  rw [hexp] at h
  simpa only [sum_eigenvalues_eq_ordered, hermitianRegularizedLogTrace] using h

/-- Hilbert--Schmidt norm in explicit Euclidean entry coordinates. This is distinct
from the operator norm used elsewhere for compact spectral support. -/
def matrixHSCoordinates {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n × Fin n) := WithLp.toLp 2 (fun ij => M ij.1 ij.2)

theorem matrixHSEnergy_eq_coordinates_norm_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matrixHSEnergy M = ‖matrixHSCoordinates M‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, matrixHSEnergy_eq_norm_sum]
  simp only [Fintype.sum_prod_type, matrixHSCoordinates]

/-- Sharp `sqrt(n) exp(T)` Hilbert--Schmidt Lipschitz bound, with no implicit
choice of matrix norm. -/
theorem hermitianRegularizedLogTrace_lipschitz_hs {n : ℕ} (A B : Hermitian n)
    (T : ℝ) (z : ℂ) :
    |hermitianRegularizedLogTrace T z A - hermitianRegularizedLogTrace T z B| ≤
      Real.sqrt n * Real.exp T * ‖matrixHSCoordinates (A.val - B.val)‖ := by
  have h := hermitianRegularizedLogTrace_lipschitz_sq A B T z
  rw [matrixHSEnergy_eq_coordinates_norm_sq] at h
  have hn : (Real.sqrt (n : ℝ))^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hexp : (Real.exp T)^2 = Real.exp (2*T) := by simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul T 2).symm
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  simpa only [mul_pow, hn, hexp, mul_assoc] using h

/-- Orthogonal Hermitian projection is a contraction for Hilbert--Schmidt energy. -/
theorem matrixHSEnergy_hermitianPart_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matrixHSEnergy (hermitianPart M).val ≤ matrixHSEnergy M := by
  have hp (i j : Fin n) : ‖(hermitianPart M).val i j‖^2 ≤
      (‖M i j‖^2 + ‖M j i‖^2) / 2 := by
    have h := norm_add_le (M i j) (star (M j i))
    rw [norm_star] at h
    have hh := mul_self_le_mul_self (norm_nonneg (M i j + star (M j i))) h
    have hn : ‖(hermitianPart M).val i j‖ = (1/2 : ℝ) * ‖M i j + star (M j i)‖ := by
      change ‖(2 : ℂ)⁻¹ * (M i j + star (M j i))‖ = _
      rw [norm_mul, norm_inv]
      norm_num
    rw [hn]
    nlinarith [sq_nonneg (‖M i j‖ - ‖M j i‖)]
  rw [matrixHSEnergy_eq_norm_sum, matrixHSEnergy_eq_norm_sum]
  calc
    _ ≤ ∑ i, ∑ j, (‖M i j‖^2 + ‖M j i‖^2) / 2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hp i j))
    _ = _ := by
      simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [Finset.sum_comm (f := fun i j => ‖M j i‖^2)]
      ring

/-- OV's vector-to-matrix coordinate permutation is a Hilbert--Schmidt isometry. -/
theorem matrixHSEnergy_matrixOfVector {n : ℕ} (v : EuclideanSpace ℂ (Fin n × Fin n)) :
    matrixHSEnergy (matrixOfVector v) = ‖v‖^2 := by
  rw [matrixHSEnergy_eq_norm_sum, EuclideanSpace.norm_sq_eq]
  simp only [matrixOfVector, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The canonical GUE trace as a function on its actual standard-Gaussian Euclidean space. -/
def gueRegularizedTraceCoordinates (N : Size) (A : Hermitian (N : ℕ))
    (s T : ℝ) (z : ℂ) (v : EuclideanSpace ℂ (Fin (N : ℕ) × Fin (N : ℕ))) : ℝ :=
  hermitianRegularizedLogTrace T z (deformedFiniteGUE N A s (hermitianPart (matrixOfVector v)))

theorem gueRegularizedTraceCoordinates_lipschitz_sq (N : Size) (A : Hermitian (N : ℕ))
    (s T : ℝ) (hs : 0 ≤ s) (z : ℂ)
    (v w : EuclideanSpace ℂ (Fin (N : ℕ) × Fin (N : ℕ))) :
    (gueRegularizedTraceCoordinates N A s T z v - gueRegularizedTraceCoordinates N A s T z w)^2 ≤
      s * Real.exp (2*T) * ‖v-w‖^2 := by
  let B := deformedFiniteGUE N A s (hermitianPart (matrixOfVector v))
  let C := deformedFiniteGUE N A s (hermitianPart (matrixOfVector w))
  have h := hermitianRegularizedLogTrace_lipschitz_sq B C T z
  have hdiff : B.val - C.val =
      (Real.sqrt (s / ((N : ℕ) : ℝ)) : ℂ) • (hermitianPart (matrixOfVector (v-w))).val := by
    ext i j
    simp only [B, C, deformedFiniteGUE, finiteGUE, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hermitianPart, Matrix.star_apply, Matrix.add_apply,
      matrixOfVector, PiLp.sub_apply, star_sub]
    ring
  have henergy : matrixHSEnergy (B.val - C.val) ≤
      (s / ((N : ℕ) : ℝ)) * ‖v-w‖^2 := by
    rw [hdiff, matrixHSEnergy]
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
      ← pow_two, Real.sq_sqrt (div_nonneg hs (Nat.cast_nonneg _)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((matrixHSEnergy_hermitianPart_le (matrixOfVector (v-w))).trans_eq
        (matrixHSEnergy_matrixOfVector (v-w))) (div_nonneg hs (Nat.cast_nonneg _))
  have hn : (((N : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast N.pos.ne'
  have hh := h.trans (mul_le_mul_of_nonneg_left henergy
    (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le))
  change (gueRegularizedTraceCoordinates N A s T z v - gueRegularizedTraceCoordinates N A s T z w)^2 ≤ _ at hh
  convert hh using 1
  field_simp

/-- The sharp Lipschitz constant on the raw standard-Gaussian coordinate space is
`sqrt(s) exp(T)`, independently of the matrix dimension. Gaussian concentration
for Lipschitz functions is a separate probabilistic theorem. -/
theorem gueRegularizedTraceCoordinates_lipschitz (N : Size) (A : Hermitian (N : ℕ))
    (s T : ℝ) (hs : 0 ≤ s) (z : ℂ) :
    LipschitzWith ⟨Real.sqrt s * Real.exp T, by positivity⟩
      (gueRegularizedTraceCoordinates N A s T z) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro v w
  change |gueRegularizedTraceCoordinates N A s T z v - gueRegularizedTraceCoordinates N A s T z w| ≤
    (Real.sqrt s * Real.exp T) * dist v w
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hs]
  have hexp : (Real.exp T)^2 = Real.exp (2*T) := by
    simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul T 2).symm
  rw [hexp]
  exact gueRegularizedTraceCoordinates_lipschitz_sq N A s T hs z v w

end HeatFlow
