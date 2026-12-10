module

public import HeatFlow.GUEFourthMoment
public import HeatFlow.MatrixCoordinateHeatAlgebra
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.Ring

/-! Exact finite holomorphic matrix-entry Stein identities. -/
@[expose] public section
noncomputable section
open MeasureTheory MvPolynomial
namespace HeatFlow

/-- Substitute the actual two-coordinate matrix reassembly into a matrix polynomial. -/
def matrixCoordinateGenerator (N : Size) (ij : EllipticCoordinateIndex N) :
    MvPolynomial (EllipticCoordinateIndex N) ℂ :=
  C (ellipticCoordinateAlpha N ij.1 ij.2) * X ij +
    C (ellipticCoordinateBeta N ij.1 ij.2) * X (ij.2, ij.1)

def matrixCoordinatePullback (N : Size) :
    MvPolynomial (EllipticCoordinateIndex N) ℂ →ₐ[ℂ]
      MvPolynomial (EllipticCoordinateIndex N) ℂ := aeval (matrixCoordinateGenerator N)

theorem pderiv_matrixCoordinateGenerator (N : Size) (i j : Fin (N : ℕ))
    (x : EllipticCoordinateIndex N) :
    pderiv (i,j) (matrixCoordinateGenerator N x) =
      C (ellipticCoordinateAlpha N i j) * matrixCoordinatePullback N (pderiv (i,j) (X x)) +
      C (ellipticCoordinateBeta N j i) * matrixCoordinatePullback N (pderiv (j,i) (X x)) := by
  rcases x with ⟨k,l⟩
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    by_cases hil : i = l <;> by_cases hjk : j = k <;>
    simp_all [matrixCoordinateGenerator, matrixCoordinatePullback,
      ellipticCoordinateAlpha, ellipticCoordinateBeta, eq_comm]

theorem pderiv_matrixCoordinatePullback (N : Size) (i j : Fin (N : ℕ))
    (p : MvPolynomial (EllipticCoordinateIndex N) ℂ) :
    pderiv (i,j) (matrixCoordinatePullback N p) =
      C (ellipticCoordinateAlpha N i j) * matrixCoordinatePullback N (pderiv (i,j) p) +
      C (ellipticCoordinateBeta N j i) * matrixCoordinatePullback N (pderiv (j,i) p) :=
  MatrixCoordinateHeatAlgebra.pderiv_aeval_two (matrixCoordinateGenerator N) _ _ _ _ _
    (pderiv_matrixCoordinateGenerator N i j) p

@[simp] theorem eval_matrixCoordinatePullback (N : Size)
    (p : MvPolynomial (EllipticCoordinateIndex N) ℂ) (x : EllipticCoordinateSpace N) :
    eval x (matrixCoordinatePullback N p) =
      eval (fun ij => ellipticCoordinateReassembly N x ij.1 ij.2) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [matrixCoordinatePullback]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ij hp =>
    simp only [map_mul, hp, eval_X]
    congr 1
    simp [matrixCoordinatePullback, matrixCoordinateGenerator, ellipticCoordinateReassembly_apply]

/-- The two chain-rule terms contract to the transposed matrix derivative. -/
theorem matrixCoordinate_stein_contraction (N : Size) (c : ℂ) (i j : Fin (N : ℕ))
    (A B : ℂ) (hdiag : i = j → A = B) :
    ellipticCoordinateAlpha N i j * ellipticCoordinatePseudo N c (i,j) *
      (ellipticCoordinateAlpha N i j * A + ellipticCoordinateBeta N j i * B) +
    ellipticCoordinateBeta N i j * ellipticCoordinatePseudo N c (j,i) *
      (ellipticCoordinateAlpha N j i * B + ellipticCoordinateBeta N i j * A) =
      c / (N : ℕ) * B := by
  by_cases hij : i = j
  · subst j
    simp [ellipticCoordinateAlpha, ellipticCoordinateBeta, ellipticCoordinatePseudo, hdiag rfl]
  · have hji := Ne.symm hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp only [ellipticCoordinateAlpha, ellipticCoordinateBeta, ellipticCoordinatePseudo,
        ite_eq_right hij, ite_eq_right hji, ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le),
        ite_eq_left hlt.le, ite_eq_right (not_le.mpr hlt)]
      have hs := ellipticCoordinateScale_sq
      linear_combination 2 * (c / (N : ℕ)) * B * hs
    · simp only [ellipticCoordinateAlpha, ellipticCoordinateBeta, ellipticCoordinatePseudo,
        ite_eq_right hij, ite_eq_right hji, ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt,
        ite_eq_right (not_le.mpr hgt), ite_eq_left hgt.le]
      have hs := ellipticCoordinateScale_sq
      linear_combination 2 * (c / (N : ℕ)) * B * hs

/-- Holomorphic matrix-entry Stein on the actual independent-coordinate construction. -/
theorem integral_ellipticCoordinateReassembly_polynomial_stein
    (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ ≤ v) (i j : Fin (N : ℕ))
    (p : MvPolynomial (EllipticCoordinateIndex N) ℂ) :
    (∫ x, ellipticCoordinateReassembly N x i j *
      eval (fun kl => ellipticCoordinateReassembly N x kl.1 kl.2) p
      ∂ellipticCoordinateLaw N v c) =
    c / (N : ℕ) * ∫ x,
      eval (fun kl => ellipticCoordinateReassembly N x kl.1 kl.2) (pderiv (j,i) p)
      ∂ellipticCoordinateLaw N v c := by
  let σ : EllipticCoordinateIndex N → ℝ := fun _ => v / (N : ℕ)
  let κ := ellipticCoordinatePseudo N c
  have hc (a : EllipticCoordinateIndex N) := allFiniteLp_ellipticProductGaussian_coordinate σ κ a
  have hp (q : MvPolynomial (EllipticCoordinateIndex N) ℂ) :
      AllFiniteLp (ellipticCoordinateLaw N v c)
        (fun x => eval (fun kl => ellipticCoordinateReassembly N x kl.1 kl.2) q) := by
    simpa only [eval_matrixCoordinatePullback, ellipticCoordinateLaw] using
      allFiniteLp_ellipticProductGaussian_polynomial σ κ (matrixCoordinatePullback N q)
  have hi (a : EllipticCoordinateIndex N) : Integrable (fun x =>
      x a * eval (fun kl => ellipticCoordinateReassembly N x kl.1 kl.2) p)
      (ellipticCoordinateLaw N v c) :=
    ((hc a).mul (hp p) 1 (by norm_num)).integrable (by norm_num)
  have hd (q : MvPolynomial (EllipticCoordinateIndex N) ℂ) : Integrable (fun x =>
      eval (fun kl => ellipticCoordinateReassembly N x kl.1 kl.2) q)
      (ellipticCoordinateLaw N v c) := (hp q 1 (by norm_num)).integrable (by norm_num)
  have hs (a b : Fin (N : ℕ)) := integral_ellipticProductGaussian_polynomial_stein
    σ κ (a,b) (ellipticCoordinatePseudo_admissible N v c h (a,b)) (matrixCoordinatePullback N p)
  simp only [pderiv_matrixCoordinatePullback, map_add, map_mul, eval_C,
    eval_matrixCoordinatePullback] at hs
  change ∀ a b, _ = _ at hs
  have hs' (a b : Fin (N : ℕ)) :
      (∫ x, x (a,b) * eval (fun kl => ellipticCoordinateReassembly N x kl.1 kl.2) p
        ∂ellipticCoordinateLaw N v c) =
      κ (a,b) * (ellipticCoordinateAlpha N a b *
        (∫ x, eval (fun kl => ellipticCoordinateReassembly N x kl.1 kl.2) (pderiv (a,b) p)
          ∂ellipticCoordinateLaw N v c) + ellipticCoordinateBeta N b a *
        (∫ x, eval (fun kl => ellipticCoordinateReassembly N x kl.1 kl.2) (pderiv (b,a) p)
          ∂ellipticCoordinateLaw N v c)) := by
    have ht := hs a b
    change (∫ x, _ ∂ellipticCoordinateLaw N v c) = κ (a,b) * (∫ x, _ ∂ellipticCoordinateLaw N v c) at ht
    rw [integral_add ((hd _).const_mul _) ((hd _).const_mul _),
      integral_const_mul, integral_const_mul] at ht
    exact ht
  have he (x : EllipticCoordinateSpace N) : ellipticCoordinateReassembly N x i j *
      eval (fun kl => ellipticCoordinateReassembly N x kl.1 kl.2) p =
      ellipticCoordinateAlpha N i j *
        (x (i,j) * eval (fun kl => ellipticCoordinateReassembly N x kl.1 kl.2) p) +
      ellipticCoordinateBeta N i j *
        (x (j,i) * eval (fun kl => ellipticCoordinateReassembly N x kl.1 kl.2) p) := by
    rw [ellipticCoordinateReassembly_apply]; ring
  simp_rw [he]
  rw [integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    integral_const_mul, integral_const_mul, hs', hs']
  simp only [← mul_assoc]
  exact matrixCoordinate_stein_contraction N c i j _ _ (by intro hij; subst j; rfl)

/-- Every holomorphic matrix polynomial has all finite moments under the law. -/
theorem EllipticGaussian.allFiniteLp_polynomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ} {X : Ω → Mat N}
    (hX : EllipticGaussian P N v c X)
    (p : MvPolynomial (EllipticCoordinateIndex N) ℂ) :
    AllFiniteLp P (fun ω => eval (fun ij => X ω ij.1 ij.2) p) := by
  have := hX.isProbabilityMeasure
  exact allFiniteLp_mvPolynomial_eval _
    (fun ij t ht => hX.memLp_entry t ht ij.1 ij.2) p

/-- Exact finite matrix-entry Stein identity, on every realization of the law. -/
theorem EllipticGaussian.integral_polynomial_entry_stein
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Size} {v : ℝ} {c : ℂ}
    {X : Ω → Mat N} (hX : EllipticGaussian P N v c X) (i j : Fin (N : ℕ))
    (p : MvPolynomial (EllipticCoordinateIndex N) ℂ) :
    (∫ ω, X ω i j * eval (fun kl => X ω kl.1 kl.2) p ∂P) =
      c / (N : ℕ) * ∫ ω, eval (fun kl => X ω kl.1 kl.2) (pderiv (j,i) p) ∂P := by
  have heq := hX.map_eq
    (ellipticCoordinateReassembly_elliptic N v c hX.norm_covariance_le)
  have he (f : Mat N → ℂ) (hf : Measurable f) :
      (∫ ω, f (X ω) ∂P) =
        ∫ x, f (ellipticCoordinateReassembly N x) ∂ellipticCoordinateLaw N v c := by
    rw [← integral_map hX.measurable.aemeasurable hf.aestronglyMeasurable, heq,
      integral_map (ellipticCoordinateReassembly N).continuous.measurable.aemeasurable
        hf.aestronglyMeasurable]
  have hc (q : MvPolynomial (EllipticCoordinateIndex N) ℂ) :
      Continuous (fun A : Mat N => eval (fun ij => A ij.1 ij.2) q) :=
    q.continuous_eval.comp (by fun_prop)
  have hm : Measurable (fun A : Mat N => A i j * eval (fun kl => A kl.1 kl.2) p) :=
    (by fun_prop : Measurable (fun A : Mat N => A i j)).mul (hc p).measurable
  rw [he (fun A : Mat N => A i j * eval (fun kl => A kl.1 kl.2) p) hm,
    he (fun A : Mat N => eval (fun kl => A kl.1 kl.2) (pderiv (j,i) p))
      (hc (pderiv (j,i) p)).measurable]
  exact integral_ellipticCoordinateReassembly_polynomial_stein N v c hX.norm_covariance_le i j p

/-- Matrix-entry polynomial Stein for the actual canonical normalized GUE law. -/
theorem integral_finiteGUELaw_polynomial_entry_stein (N : Size) (s : ℝ) (hs : 0 ≤ s)
    (i j : Fin (N : ℕ)) (p : MvPolynomial (EllipticCoordinateIndex N) ℂ) :
    (∫ A : Mat N, A i j * eval (fun kl => A kl.1 kl.2) p ∂finiteGUELaw N s) =
      (s : ℂ) / (N : ℕ) * ∫ A : Mat N,
        eval (fun kl => A kl.1 kl.2) (pderiv (j,i) p) ∂finiteGUELaw N s := by
  have hc (q : MvPolynomial (EllipticCoordinateIndex N) ℂ) :
      Continuous (fun A : Mat N => eval (fun ij => A ij.1 ij.2) q) :=
    q.continuous_eval.comp (by fun_prop)
  have hm : Measurable (fun A : Mat N => A i j * eval (fun kl => A kl.1 kl.2) p) :=
    (by fun_prop : Measurable (fun A : Mat N => A i j)).mul (hc p).measurable
  rw [finiteGUELaw, integral_map (measurable_finiteGUE N s).aemeasurable
      hm.aestronglyMeasurable,
    integral_map (measurable_finiteGUE N s).aemeasurable (hc _).measurable.aestronglyMeasurable]
  exact (finiteGUE_elliptic N s hs).integral_polynomial_entry_stein i j p

end HeatFlow
