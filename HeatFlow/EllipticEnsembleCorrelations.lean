module

public import HeatFlow.ProjectionDeterminantMarginals
public import HeatFlow.GaussianProductPolynomialMoments
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section
noncomputable section

open MeasureTheory Finset Polynomial

namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω]

theorem AllFiniteLp.pow {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℂ}
    (hf : AllFiniteLp P f) (k : ℕ) : AllFiniteLp P (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using AllFiniteLp.const P 1
  | succ k hk => simpa [pow_succ] using hk.mul hf

/-- Finite moments persist under univariate polynomial evaluation. -/
theorem allFiniteLp_polynomial_eval {P : Measure Ω} [IsFiniteMeasure P]
    (f : Ω → ℂ) (hf : AllFiniteLp P f) (p : ℂ[X]) :
    AllFiniteLp P (fun x => p.eval (f x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial k a => simpa using (hf.pow k).const_mul a

/-- Any finite polynomial-kernel configuration has every finite moment when its points do. -/
theorem allFiniteLp_ellipticProjectionKernelDeterminant {P : Measure Ω} [IsFiniteMeasure P]
    (N : Size) (c : ℂ) {m : ℕ} (x : Ω → Fin m → ℂ)
    (hx : ∀ i, AllFiniteLp P (fun ω => x ω i)) :
    AllFiniteLp P (fun ω => kernelConfigurationDeterminant (ellipticProjectionKernel N c) (x ω)) := by
  apply allFiniteLp_det
  intro i j
  simp only [Matrix.of_apply, ellipticProjectionKernel, orthogonalProjectionKernel]
  apply AllFiniteLp.finset_sum
  intro k hk
  have h := (allFiniteLp_polynomial_eval (fun ω => x ω i) (hx i) (heatHermite N c k)).mul
    (allFiniteLp_polynomial_eval (fun ω => x ω j) (hx j) (heatHermite N c k)).star
  simpa only [div_eq_mul_inv, mul_comm] using h.const_mul
    ((ellipticHermiteNormSq N k : ℂ)⁻¹)

/-- Simultaneous relabeling of a kernel configuration leaves its determinant unchanged. -/
theorem kernelConfigurationDeterminant_comp_equiv {E : Type*} (K : E → E → ℂ)
    {m n : ℕ} (x : Fin n → E) (e : Fin m ≃ Fin n) :
    kernelConfigurationDeterminant K (x ∘ e) = kernelConfigurationDeterminant K x := by
  exact Matrix.det_submatrix_equiv_self e (Matrix.of fun i j => K (x i) (x j))

/-- Product-Fubini written using the first coordinate of a finite tuple. -/
theorem integral_pi_cons {E : Type*} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    {k : ℕ} (f : (Fin (k + 1) → E) → ℂ)
    (hf : Integrable f (Measure.pi fun _ : Fin (k + 1) => μ)) :
    (∫ y, f y ∂(Measure.pi fun _ : Fin (k + 1) => μ)) =
      ∫ y : Fin k → E, ∫ u, f (Fin.cons u y) ∂μ ∂(Measure.pi fun _ : Fin k => μ) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => E) 0).symm
  have hme : MeasurePreserving e (μ.prod (Measure.pi fun _ : Fin k => μ))
      (Measure.pi fun _ : Fin (k + 1) => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm
  have he (p : E × (Fin k → E)) : e p = (Fin.cons p.1 p.2 : Fin (k + 1) → E) := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [← hme.integral_comp']
  have hcomp : Integrable (fun p : E × (Fin k → E) => f (e p))
      (μ.prod (Measure.pi fun _ : Fin k => μ)) := hme.integrable_comp_of_integrable hf
  simpa only [he] using integral_prod_symm (fun p : E × (Fin k → E) => f (e p)) hcomp

/-- Integrability of kernel determinants with any number of free and fixed particles. -/
theorem integrable_ellipticProjectionKernelDeterminant_append (N : Size) (c : ℂ)
    {k m : ℕ} (x : Fin m → ℂ) :
    Integrable (fun y : Fin k → ℂ =>
      kernelConfigurationDeterminant (ellipticProjectionKernel N c) (Fin.append y x))
      (Measure.pi fun _ : Fin k => ellipticParticleReference N c) := by
  apply (allFiniteLp_ellipticProjectionKernelDeterminant N c (fun y => Fin.append y x) ?_
    1 (by norm_num)).integrable le_rfl
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact allFiniteLp_ellipticProductGaussian_coordinate
      (fun _ : Fin k => (1 / (N : ℝ))) (fun _ : Fin k => c / (N : ℂ)) j
  · simpa only [Fin.append_right] using
      AllFiniteLp.const (Measure.pi fun _ : Fin k => ellipticParticleReference N c) (x j)

/-- Full finite-product marginal of the actual elliptic polynomial projection determinant. -/
theorem integral_ellipticProjectionKernelDeterminant_append (N : Size) (c : ℂ) (hc : ‖c‖ < 1)
    {k m : ℕ} (x : Fin m → ℂ) :
    (∫ y : Fin k → ℂ,
      kernelConfigurationDeterminant (ellipticProjectionKernel N c) (Fin.append y x)
      ∂(Measure.pi fun _ : Fin k => ellipticParticleReference N c)) =
      (∏ j ∈ Finset.range k, (((N : ℕ) : ℂ) - ((m + j : ℕ) : ℂ))) *
        kernelConfigurationDeterminant (ellipticProjectionKernel N c) x := by
  induction k with
  | zero =>
      have he (y : Fin 0 → ℂ) : Fin.append y x = x ∘ Fin.cast (Nat.zero_add m) := by
        exact Fin.append_left_nil y x rfl
      simp_rw [he]
      have hd : kernelConfigurationDeterminant (ellipticProjectionKernel N c)
          (x ∘ Fin.cast (Nat.zero_add m)) =
          kernelConfigurationDeterminant (ellipticProjectionKernel N c) x :=
        kernelConfigurationDeterminant_comp_equiv _ x (finCongr (Nat.zero_add m))
      simp [hd]
  | succ k hk =>
      rw [integral_pi_cons _ _ (integrable_ellipticProjectionKernelDeterminant_append N c x)]
      have he (y : Fin k → ℂ) (u : ℂ) :
          kernelConfigurationDeterminant (ellipticProjectionKernel N c)
            (Fin.append (Fin.cons u y) x) =
          kernelConfigurationDeterminant (ellipticProjectionKernel N c)
            (Fin.cons u (Fin.append y x)) := by
        rw [Fin.append_cons]
        exact kernelConfigurationDeterminant_comp_equiv _ _ (finCongr (Nat.add_right_comm k 1 m))
      simp_rw [he, integral_ellipticProjectionKernelDeterminant_cons N c hc]
      rw [integral_const_mul, hk, Finset.prod_range_succ]
      push_cast
      ring

/-- Integrating out all but m particles gives exactly the complementary factorial. -/
theorem integral_ellipticProjectionKernelDeterminant_complement (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) {m : ℕ} (hm : m ≤ (N : ℕ)) (x : Fin m → ℂ) :
    (∫ y : Fin ((N : ℕ) - m) → ℂ,
      kernelConfigurationDeterminant (ellipticProjectionKernel N c) (Fin.append y x)
      ∂(Measure.pi fun _ : Fin ((N : ℕ) - m) => ellipticParticleReference N c)) =
      (((N : ℕ) - m).factorial : ℂ) *
        kernelConfigurationDeterminant (ellipticProjectionKernel N c) x := by
  rw [integral_ellipticProjectionKernelDeterminant_append N c hc]
  congr 1
  rw [← Nat.descFactorial_self ((N : ℕ) - m), Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' : j ≤ (N : ℕ) - m := Nat.le_of_lt (Finset.mem_range.mp hj)
  rw [Nat.cast_sub (hj')]
  rw [Nat.cast_sub hm]
  push_cast
  ring

/-- Ordered marginal of the normalized ensemble density, relative to the scalar reference. -/
def ellipticEnsembleMarginalDensity (N : Size) (c : ℂ) {m : ℕ}
    (hm : m ≤ (N : ℕ)) (x : Fin m → ℂ) : ℝ :=
  ∫ y : Fin ((N : ℕ) - m) → ℂ,
    ellipticEnsembleDensity N
      ((Fin.append y x) ∘ Fin.cast (Nat.sub_add_cancel hm).symm)
    ∂(Measure.pi fun _ : Fin ((N : ℕ) - m) => ellipticParticleReference N c)

/-- The correlation function uses the usual falling-factorial normalization. -/
def ellipticEnsembleCorrelation (N : Size) (c : ℂ) {m : ℕ}
    (hm : m ≤ (N : ℕ)) (x : Fin m → ℂ) : ℝ :=
  ((N : ℕ).factorial : ℝ) / (((N : ℕ) - m).factorial : ℝ) *
    ellipticEnsembleMarginalDensity N c hm x

/-- The normalized joint density after adjoining the complementary particle coordinates. -/
theorem ellipticEnsembleDensity_append_eq_kernel (N : Size) (c : ℂ)
    {m : ℕ} (hm : m ≤ (N : ℕ)) (x : Fin m → ℂ)
    (y : Fin ((N : ℕ) - m) → ℂ) :
    (ellipticEnsembleDensity N
      ((Fin.append y x) ∘ Fin.cast (Nat.sub_add_cancel hm).symm) : ℂ) =
      kernelConfigurationDeterminant (ellipticProjectionKernel N c) (Fin.append y x) /
        ((N : ℕ).factorial : ℂ) := by
  rw [ellipticEnsembleDensity_eq_det_kernel]
  change kernelConfigurationDeterminant (ellipticProjectionKernel N c)
      ((Fin.append y x) ∘ Fin.cast (Nat.sub_add_cancel hm).symm) / _ = _
  exact congrArg (fun z : ℂ => z / ((N : ℕ).factorial : ℂ))
    (kernelConfigurationDeterminant_comp_equiv _ _ (finCongr (Nat.sub_add_cancel hm).symm))

/-- Literal ordered marginals of the normalized density have the determinantal value. -/
theorem ellipticEnsembleMarginalDensity_eq_det_kernel (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) {m : ℕ} (hm : m ≤ (N : ℕ)) (x : Fin m → ℂ) :
    (ellipticEnsembleMarginalDensity N c hm x : ℂ) =
      (((N : ℕ) - m).factorial : ℂ) / ((N : ℕ).factorial : ℂ) *
        kernelConfigurationDeterminant (ellipticProjectionKernel N c) x := by
  unfold ellipticEnsembleMarginalDensity
  rw [← integral_complex_ofReal]
  simp_rw [ellipticEnsembleDensity_append_eq_kernel N c hm x]
  rw [integral_div, integral_ellipticProjectionKernelDeterminant_complement N c hc hm]
  ring

/-- The actual polynomial ensemble has determinantal correlations relative to its scalar reference. -/
theorem ellipticEnsembleCorrelation_eq_det_kernel (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) {m : ℕ} (hm : m ≤ (N : ℕ)) (x : Fin m → ℂ) :
    (ellipticEnsembleCorrelation N c hm x : ℂ) =
      kernelConfigurationDeterminant (ellipticProjectionKernel N c) x := by
  simp only [ellipticEnsembleCorrelation, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast]
  rw [ellipticEnsembleMarginalDensity_eq_det_kernel N c hc hm]
  have hN : (((N : ℕ).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm' : ((((N : ℕ) - m).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Real-valued form of the exact correlation determinant. -/
theorem ellipticEnsembleCorrelation_eq_re_det_kernel (N : Size) (c : ℂ)
    (hc : ‖c‖ < 1) {m : ℕ} (hm : m ≤ (N : ℕ)) (x : Fin m → ℂ) :
    ellipticEnsembleCorrelation N c hm x =
      (kernelConfigurationDeterminant (ellipticProjectionKernel N c) x).re := by
  exact congrArg Complex.re (ellipticEnsembleCorrelation_eq_det_kernel N c hc hm x)

end HeatFlow
