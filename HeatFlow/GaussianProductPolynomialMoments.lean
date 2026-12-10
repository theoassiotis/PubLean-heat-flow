module

public import HeatFlow.HeatCharpolyMoments
public import HeatFlow.GaussianEllipticCoefficients
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace HeatFlow

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Polynomial evaluation preserves membership in every finite `Lᵖ`. -/
theorem allFiniteLp_mvPolynomial_eval {P : Measure Ω} [IsFiniteMeasure P]
    (f : Ω → ι → ℂ) (hf : ∀ i, AllFiniteLp P (fun ω => f ω i))
    (p : MvPolynomial ι ℂ) : AllFiniteLp P (fun ω => MvPolynomial.eval (f ω) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using AllFiniteLp.const P c
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hf i)

theorem AllFiniteLp.star {P : Measure Ω} {f : Ω → ℂ} (hf : AllFiniteLp P f) :
    AllFiniteLp P (fun ω => star (f ω)) := fun p hp => (hf p hp).star

/-- The actual finite product of the constructed scalar elliptic Gaussian laws. -/
def ellipticProductGaussian [Fintype ι] (σ : ι → ℝ) (κ : ι → ℂ) : Measure (ι → ℂ) :=
  Measure.pi (fun i => ellipticScalarGaussian (σ i) (κ i))

instance ellipticProductGaussian_probability [Fintype ι] (σ : ι → ℝ) (κ : ι → ℂ) :
    IsProbabilityMeasure (ellipticProductGaussian σ κ) := by
  unfold ellipticProductGaussian
  infer_instance

/-- Each coordinate of the finite product Gaussian has every finite moment. -/
theorem allFiniteLp_ellipticProductGaussian_coordinate [Fintype ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (i : ι) :
    AllFiniteLp (ellipticProductGaussian σ κ) (fun x => x i) := by
  intro p hp
  exact (IsGaussian.memLp_id (ellipticScalarGaussian (σ i) (κ i)) p hp).comp_measurePreserving
    (measurePreserving_eval (fun i => ellipticScalarGaussian (σ i) (κ i)) i)

/-- Every polynomial under the actual finite product Gaussian has every finite moment. -/
theorem allFiniteLp_ellipticProductGaussian_polynomial [Fintype ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (p : MvPolynomial ι ℂ) :
    AllFiniteLp (ellipticProductGaussian σ κ) (fun x => MvPolynomial.eval x p) :=
  allFiniteLp_mvPolynomial_eval id (allFiniteLp_ellipticProductGaussian_coordinate σ κ) p

/-- Mixed polynomial moments are integrable under the genuine product law. -/
theorem integrable_ellipticProductGaussian_polynomial_mul_star [Fintype ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (p q : MvPolynomial ι ℂ) :
    Integrable (fun x => MvPolynomial.eval x p * star (MvPolynomial.eval x q))
      (ellipticProductGaussian σ κ) := by
  exact ((allFiniteLp_ellipticProductGaussian_polynomial σ κ p).mul
    (allFiniteLp_ellipticProductGaussian_polynomial σ κ q).star 1 (by norm_num)).integrable le_rfl

/-- Squared polynomial norms are integrable without any additional analytic premise. -/
theorem integrable_ellipticProductGaussian_polynomial_norm_sq [Fintype ι]
    (σ : ι → ℝ) (κ : ι → ℂ) (p : MvPolynomial ι ℂ) :
    Integrable (fun x => ‖MvPolynomial.eval x p‖ ^ 2) (ellipticProductGaussian σ κ) :=
  (allFiniteLp_ellipticProductGaussian_polynomial σ κ p 2 (by norm_num)).integrable_norm_pow
    (by norm_num : (2 : ℕ) ≠ 0)

/-- The product of one distinguished scalar law and the remaining scalar laws
also supplies all polynomial moments, in the `Option` coordinate convention. -/
theorem allFiniteLp_ellipticProductGaussian_option [Fintype ι]
    (σ₀ : ℝ) (κ₀ : ℂ) (σ : ι → ℝ) (κ : ι → ℂ)
    (p : MvPolynomial (Option ι) ℂ) :
    AllFiniteLp ((ellipticScalarGaussian σ₀ κ₀).prod (ellipticProductGaussian σ κ))
      (fun x : ℂ × (ι → ℂ) => MvPolynomial.eval (fun i => i.elim x.1 x.2) p) := by
  apply allFiniteLp_mvPolynomial_eval
  intro i
  cases i with
  | none =>
    intro r hr
    exact (IsGaussian.memLp_id (ellipticScalarGaussian σ₀ κ₀) r hr).comp_fst _
  | some i =>
    intro r hr
    exact (allFiniteLp_ellipticProductGaussian_coordinate σ κ i r hr).comp_snd _

/-- Product-integrability needed for Fubini in the distinguished coordinate. -/
theorem integrable_ellipticProductGaussian_option_norm_sq [Fintype ι]
    (σ₀ : ℝ) (κ₀ : ℂ) (σ : ι → ℝ) (κ : ι → ℂ)
    (p : MvPolynomial (Option ι) ℂ) :
    Integrable (fun x : ℂ × (ι → ℂ) =>
      ‖MvPolynomial.eval (fun i => i.elim x.1 x.2) p‖ ^ 2)
      ((ellipticScalarGaussian σ₀ κ₀).prod (ellipticProductGaussian σ κ)) :=
  (allFiniteLp_ellipticProductGaussian_option σ₀ κ₀ σ κ p 2 (by norm_num)).integrable_norm_pow
    (by norm_num : (2 : ℕ) ≠ 0)

/-- The `Option`-indexed product law is the same actual product law as the
scalar distinguished coordinate together with its remaining coordinates. -/
theorem integral_ellipticProductGaussian_option_norm_sq_eq_prod [Fintype ι]
    (σ₀ : ℝ) (κ₀ : ℂ) (σ : ι → ℝ) (κ : ι → ℂ)
    (p : MvPolynomial (Option ι) ℂ) :
    (∫ x : Option ι → ℂ, ‖MvPolynomial.eval x p‖ ^ 2
      ∂ellipticProductGaussian (fun i => i.elim σ₀ σ) (fun i => i.elim κ₀ κ)) =
    ∫ x : ℂ × (ι → ℂ), ‖MvPolynomial.eval (fun i => i.elim x.1 x.2) p‖ ^ 2
      ∂(ellipticScalarGaussian σ₀ κ₀).prod (ellipticProductGaussian σ κ) := by
  let μ : Option ι → Measure ℂ :=
    fun i => ellipticScalarGaussian (i.elim σ₀ σ) (i.elim κ₀ κ)
  change (∫ x : Option ι → ℂ, ‖MvPolynomial.eval x p‖ ^ 2 ∂Measure.pi μ) = _
  rw [← Measure.pi_map_piOptionEquivProd μ,
    integral_map_equiv]
  have hs (x : (ι → ℂ) × ℂ) :
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℂ)).symm x =
        (fun i => i.elim x.2 x.1) := by
    funext i
    cases i <;> rfl
  simp only [hs]
  exact integral_prod_swap (μ := ellipticScalarGaussian σ₀ κ₀)
    (ν := ellipticProductGaussian σ κ)
    (fun x : ℂ × (ι → ℂ) => ‖MvPolynomial.eval (fun i => i.elim x.1 x.2) p‖ ^ 2)

end HeatFlow
