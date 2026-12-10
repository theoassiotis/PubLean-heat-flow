module

public import HeatFlow.GaussianProductStein
public import HeatFlow.EllipticGaussianCoordinates
public import HeatFlow.GaussianTraceMoments
import Mathlib.Tactic.Ring

/-!
Finite fourth moments for the Gaussian matrix law used in arXiv:2608.05185v2,
§5. Wick pairings are proved from the checked product-coordinate Stein identity,
then transported through the actual canonical Gaussian law. This module proves
no limiting spectral law. No independence between different sizes is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace HeatFlow

/-- A finite linear form in the independent scalar Gaussian coordinates. -/
def gaussianLinearForm {ι : Type*} [Fintype ι] (a : ι → ℂ) (x : ι → ℂ) : ℂ :=
  ∑ i, a i * x i

theorem allFiniteLp_gaussianLinearForm {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (κ a : ι → ℂ) :
    AllFiniteLp (ellipticProductGaussian σ κ) (gaussianLinearForm a) := by
  exact AllFiniteLp.finset_sum Finset.univ _ fun i _ =>
    (allFiniteLp_ellipticProductGaussian_coordinate σ κ i).const_mul (a i)

theorem integral_gaussianLinearForm_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (h : ∀ i, ‖κ i‖ ≤ σ i) (a b : ι → ℂ) :
    (∫ x, gaussianLinearForm a x * gaussianLinearForm b x ∂ellipticProductGaussian σ κ) =
      ∑ i, κ i * a i * b i := by
  have hc (i : ι) := allFiniteLp_ellipticProductGaussian_coordinate σ κ i
  have hi (i j : ι) : Integrable (fun x : ι → ℂ => (a i * b j) * (x i * x j))
      (ellipticProductGaussian σ κ) :=
    (((hc i).mul (hc j)).const_mul _ 1 (by norm_num)).integrable (by norm_num)
  have he (x : ι → ℂ) : gaussianLinearForm a x * gaussianLinearForm b x =
      ∑ i, ∑ j, (a i * b j) * (x i * x j) := by
    simp only [gaussianLinearForm, Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul,
    integral_ellipticProductGaussian_coordinate_mul σ κ _ _ (h _)]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl; intro i _; ring

/-- Wick's three pairings for arbitrary finite linear forms in the actual product law. -/
theorem integral_gaussianLinearForm_fourfold {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (h : ∀ i, ‖κ i‖ ≤ σ i) (a b c d : ι → ℂ) :
    (∫ x, gaussianLinearForm a x * (gaussianLinearForm b x *
      gaussianLinearForm c x * gaussianLinearForm d x) ∂ellipticProductGaussian σ κ) =
      (∑ i, κ i * a i * b i) * (∑ i, κ i * c i * d i) +
      (∑ i, κ i * a i * c i) * (∑ i, κ i * b i * d i) +
      (∑ i, κ i * a i * d i) * (∑ i, κ i * b i * c i) := by
  have hc (i : ι) := allFiniteLp_ellipticProductGaussian_coordinate σ κ i
  have hi (i j k l : ι) : Integrable (fun x : ι → ℂ =>
      (a i * b j * c k * d l) * (x i * (x j * x k * x l)))
      (ellipticProductGaussian σ κ) :=
    (((hc i).mul (((hc j).mul (hc k)).mul (hc l))).const_mul _ 1 (by norm_num)).integrable (by norm_num)
  have he (x : ι → ℂ) : gaussianLinearForm a x * (gaussianLinearForm b x *
      gaussianLinearForm c x * gaussianLinearForm d x) =
      ∑ i, ∑ j, ∑ k, ∑ l, (a i * b j * c k * d l) * (x i * (x j * x k * x l)) := by
    unfold gaussianLinearForm
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [mul_assoc (∑ j, b j * x j) (∑ k, c k * x k) (∑ l, d l * x l),
      ← mul_assoc (a i * x i), Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [← mul_assoc (a i * x i * (b j * x j)) (∑ k, c k * x k) (∑ l, d l * x l),
      Finset.mul_sum Finset.univ (fun k => c k * x k) (a i * x i * (b j * x j)),
      Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi i j k l)]
  simp_rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => hi _ j k l)]
  simp_rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hi _ _ k l)]
  simp_rw [integral_finsetSum _ (fun l _ => hi _ _ _ l), integral_const_mul,
    integral_ellipticProductGaussian_coordinate_fourfold σ κ h]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

  simp only [Fintype.sum_mul_sum]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    all_goals
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
  · apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring

/-- Coefficients of a matrix entry in the independent-coordinate reassembly. -/
def ellipticEntryCoefficients (N : Size) (i j : Fin (N : ℕ))
    (kl : EllipticCoordinateIndex N) : ℂ :=
  (if kl = (i,j) then ellipticCoordinateAlpha N i j else 0) +
  (if kl = (j,i) then ellipticCoordinateBeta N i j else 0)

@[simp] theorem gaussianLinearForm_ellipticEntryCoefficients (N : Size)
    (i j : Fin (N : ℕ)) (x : EllipticCoordinateSpace N) :
    gaussianLinearForm (ellipticEntryCoefficients N i j) x =
      ellipticCoordinateReassembly N x i j := by
  simp [gaussianLinearForm, ellipticEntryCoefficients, add_mul, Finset.sum_add_distrib,
    ellipticCoordinateReassembly_apply]

/-- Entrywise fourth Wick identity for the actual reassembled elliptic Gaussian matrix. -/
theorem integral_ellipticCoordinateReassembly_fourfold (N : Size) (v : ℝ) (c : ℂ)
    (h : ‖c‖ ≤ v) (i j k l p q r s : Fin (N : ℕ)) :
    (∫ x, ellipticCoordinateReassembly N x i j *
      (ellipticCoordinateReassembly N x k l * ellipticCoordinateReassembly N x p q *
      ellipticCoordinateReassembly N x r s) ∂ellipticCoordinateLaw N v c) =
    (c / (N : ℕ)) ^ 2 *
      ((if i = l then 1 else 0) * (if j = k then 1 else 0) *
        (if p = s then 1 else 0) * (if q = r then 1 else 0) +
       (if i = q then 1 else 0) * (if j = p then 1 else 0) *
        (if k = s then 1 else 0) * (if l = r then 1 else 0) +
       (if i = s then 1 else 0) * (if j = r then 1 else 0) *
        (if k = q then 1 else 0) * (if l = p then 1 else 0)) := by
  let σ : EllipticCoordinateIndex N → ℝ := fun _ => v / (N : ℕ)
  let κ := ellipticCoordinatePseudo N c
  have ha := ellipticCoordinatePseudo_admissible N v c h
  have hp (i j k l : Fin (N : ℕ)) :
      (∑ a, κ a * ellipticEntryCoefficients N i j a * ellipticEntryCoefficients N k l a) =
      c / (N : ℕ) * (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
    rw [← integral_gaussianLinearForm_mul σ κ ha]
    simpa only [gaussianLinearForm_ellipticEntryCoefficients, ellipticCoordinateLaw] using
      integral_ellipticCoordinateReassembly_mul N v c h i j k l
  have hw := integral_gaussianLinearForm_fourfold σ κ ha
    (ellipticEntryCoefficients N i j) (ellipticEntryCoefficients N k l)
    (ellipticEntryCoefficients N p q) (ellipticEntryCoefficients N r s)
  simp only [gaussianLinearForm_ellipticEntryCoefficients] at hw
  change (∫ x, _ ∂ellipticProductGaussian σ κ) = _
  rw [hw, hp, hp, hp, hp, hp, hp]
  ring

/-- The cyclic entry expansion of a fourth trace. -/
theorem trace_pow_four_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A ^ 4) = ∑ i, ∑ j, ∑ k, ∑ l, A i j * (A j k * A k l * A l i) := by
  have he : A ^ 4 = A * (A * (A * A)) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [he]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

/-- The cyclic fourth-entry pairing, before finite-index counting. -/
theorem integral_ellipticCoordinateReassembly_cyclic_fourfold
    (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ ≤ v) (i j k l : Fin (N : ℕ)) :
    (∫ x, ellipticCoordinateReassembly N x i j *
      (ellipticCoordinateReassembly N x j k * ellipticCoordinateReassembly N x k l *
       ellipticCoordinateReassembly N x l i) ∂ellipticCoordinateLaw N v c) =
      (c / (N : ℕ)) ^ 2 *
        ((if i = k then 1 else 0) + (if i = j ∧ j = k ∧ k = l then 1 else 0) +
          (if j = l then 1 else 0)) := by
  rw [integral_ellipticCoordinateReassembly_fourfold N v c h]
  congr 1
  have indicator_mul (P Q : Prop) [Decidable P] [Decidable Q] :
      (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) =
        if P ∧ Q then 1 else 0 := by
    by_cases hP : P <;> simp [hP]
  have outerPair : (i = k ∧ k = i) ↔ i = k :=
    ⟨And.left, fun h => ⟨h, h.symm⟩⟩
  have middlePair : (((i = l ∧ j = k) ∧ j = i) ∧ k = l) ↔
      i = j ∧ j = k ∧ k = l := by
    constructor
    · rintro ⟨⟨⟨_, hjk⟩, hji⟩, hkl⟩
      exact ⟨hji.symm, hjk, hkl⟩
    · rintro ⟨hij, hjk, hkl⟩
      exact ⟨⟨⟨hij.trans (hjk.trans hkl), hjk⟩, hij.symm⟩, hkl⟩
  simp only [ite_true, one_mul, mul_one, indicator_mul, outerPair, middlePair, and_self]

/-- Exact finite fourth trace moment for the actual coordinate ensemble. -/
theorem integral_ellipticCoordinateReassembly_trace_pow_four
    (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ ≤ v) :
    (∫ x, Matrix.trace ((ellipticCoordinateReassembly N x) ^ 4)
      ∂ellipticCoordinateLaw N v c) =
      (c / (N : ℕ)) ^ 2 * (2 * (N : ℂ) ^ 3 + (N : ℂ)) := by
  have hc (i j : Fin (N : ℕ)) := allFiniteLp_ellipticCoordinateReassembly_entry N v c i j
  have hi (i j k l : Fin (N : ℕ)) : Integrable (fun x =>
      ellipticCoordinateReassembly N x i j * (ellipticCoordinateReassembly N x j k *
      ellipticCoordinateReassembly N x k l * ellipticCoordinateReassembly N x l i))
      (ellipticCoordinateLaw N v c) :=
    ((hc i j).mul (((hc j k).mul (hc k l)).mul (hc l i)) 1 (by norm_num)).integrable (by norm_num)
  simp_rw [trace_pow_four_eq_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi i j k l)]
  simp_rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => hi _ j k l)]
  simp_rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hi _ _ k l)]
  simp_rw [integral_finsetSum _ (fun l _ => hi _ _ _ l),
    integral_ellipticCoordinateReassembly_cyclic_fourfold N v c h]
  simp only [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_const, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    nsmul_eq_mul, mul_one]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- Fourth traces are intrinsically integrable under the Gaussian contract. -/
theorem EllipticGaussian.integrable_trace_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ} {X : Ω → Mat N}
    (hX : EllipticGaussian P N v c X) :
    Integrable (fun ω => Matrix.trace (X ω ^ 4)) P := by
  have := hX.isProbabilityMeasure
  have hc (i j : Fin (N : ℕ)) : AllFiniteLp P (fun ω => X ω i j) :=
    fun p hp => hX.memLp_entry p hp i j
  have ht : AllFiniteLp P (fun ω => Matrix.trace (X ω ^ 4)) := by
    simp_rw [trace_pow_four_eq_sum]
    apply AllFiniteLp.finset_sum; intro i _
    apply AllFiniteLp.finset_sum; intro j _
    apply AllFiniteLp.finset_sum; intro k _
    apply AllFiniteLp.finset_sum; intro l _
    exact (hc i j).mul (((hc j k).mul (hc k l)).mul (hc l i))
  exact (ht 1 (by norm_num)).integrable (by norm_num)

/-- Fourth trace moment on any realization of the elliptic Gaussian law. -/
theorem EllipticGaussian.integral_trace_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ} {X : Ω → Mat N}
    (hX : EllipticGaussian P N v c X) :
    (∫ ω, Matrix.trace (X ω ^ 4) ∂P) =
      (c / (N : ℕ)) ^ 2 * (2 * (N : ℂ) ^ 3 + (N : ℂ)) := by
  have hm : Measurable (fun A : Mat N => Matrix.trace (A ^ 4)) := by fun_prop
  have heq := hX.map_eq
    (ellipticCoordinateReassembly_elliptic N v c hX.norm_covariance_le)
  calc
    _ = ∫ A, Matrix.trace (A ^ 4) ∂P.map X :=
      (integral_map hX.measurable.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ A, Matrix.trace (A ^ 4)
        ∂(ellipticCoordinateLaw N v c).map (ellipticCoordinateReassembly N) := by rw [heq]
    _ = _ := (integral_map (ellipticCoordinateReassembly N).continuous.measurable.aemeasurable
      hm.aestronglyMeasurable).trans
      (integral_ellipticCoordinateReassembly_trace_pow_four N v c hX.norm_covariance_le)

/-- The exact normalized fourth moment at the Hermitian covariance boundary. -/
theorem EllipticGaussian.integral_normalized_trace_pow_four_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size} {s : ℝ}
    {X : Ω → Mat N} (hX : EllipticGaussian P N s (s : ℂ) X) :
    (∫ ω, (Matrix.trace (X ω ^ 4)).re / (N : ℝ) ∂P) =
      2 * s ^ 2 + s ^ 2 / (N : ℝ) ^ 2 := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast N.ne_zero
  have he : ((s : ℂ) / (N : ℕ)) ^ 2 * (2 * (N : ℂ) ^ 3 + (N : ℂ)) =
      (((N : ℝ) * (2 * s ^ 2 + s ^ 2 / (N : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hr : (∫ ω, (Matrix.trace (X ω ^ 4)).re ∂P) =
      (∫ ω, Matrix.trace (X ω ^ 4) ∂P).re := by
    exact integral_re hX.integrable_trace_pow_four
  rw [integral_div, hr,
    hX.integral_trace_pow_four, he, Complex.ofReal_re]
  have hnR : (N : ℝ) ≠ 0 := by exact_mod_cast N.ne_zero
  exact mul_div_cancel_left₀ _ hnR

/-- The canonical normalized GUE law has fourth moment `2s²+s²/N²`, including `s=0`. -/
theorem integral_finiteGUELaw_normalized_trace_pow_four (N : Size) (s : ℝ) (hs : 0 ≤ s) :
    (∫ A : Mat N, (Matrix.trace (A ^ 4)).re / (N : ℝ) ∂finiteGUELaw N s) =
      2 * s ^ 2 + s ^ 2 / (N : ℝ) ^ 2 := by
  rw [finiteGUELaw, integral_map (measurable_finiteGUE N s).aemeasurable (by fun_prop)]
  exact (finiteGUE_elliptic N s hs).integral_normalized_trace_pow_four_real

end HeatFlow
