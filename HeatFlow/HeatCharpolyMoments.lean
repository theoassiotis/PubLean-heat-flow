module

public import HeatFlow.ExpectedWeightedNorm
public import HeatFlow.GaussianIntegrability
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
Finite analytic prerequisites for Gaussian heat-characteristic polynomials.
These are finite-dimensional integrability statements, not the asymptotic
moment-transfer or determinant estimates moment-transfer and target-moment.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Polynomial
open scoped ENNReal Topology

namespace HeatFlow

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- A complex random variable belongs to every finite `Lᵖ`. -/
def AllFiniteLp (P : Measure Ω) (f : Ω → ℂ) : Prop :=
  ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p P

theorem AllFiniteLp.const (P : Measure Ω) [IsFiniteMeasure P] (c : ℂ) :
    AllFiniteLp P (fun _ => c) := fun _ _ => memLp_const c

theorem AllFiniteLp.add {P : Measure Ω} {f g : Ω → ℂ}
    (hf : AllFiniteLp P f) (hg : AllFiniteLp P g) :
    AllFiniteLp P (fun ω => f ω + g ω) := fun p hp => (hf p hp).add (hg p hp)

theorem AllFiniteLp.const_mul {P : Measure Ω} {f : Ω → ℂ}
    (hf : AllFiniteLp P f) (c : ℂ) : AllFiniteLp P (fun ω => c * f ω) :=
  fun p hp => (hf p hp).const_mul c

theorem AllFiniteLp.mul {P : Measure Ω} {f g : Ω → ℂ}
    (hf : AllFiniteLp P f) (hg : AllFiniteLp P g) :
    AllFiniteLp P (fun ω => f ω * g ω) := by
  intro p hp
  have h2p : (2 : ℝ≥0∞) * p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    rw [ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]
    rw [← add_mul]
    rw [ENNReal.HolderConjugate.inv_add_inv_eq_one 2 2, one_mul]⟩
  exact (hf (2 * p) h2p).mul (hg (2 * p) h2p)

theorem AllFiniteLp.finset_sum {P : Measure Ω} (s : Finset ι) (f : ι → Ω → ℂ)
    (hf : ∀ i ∈ s, AllFiniteLp P (f i)) :
    AllFiniteLp P (fun ω => ∑ i ∈ s, f i ω) := by
  intro p hp
  exact memLp_finsetSum s fun i hi => hf i hi p hp

theorem AllFiniteLp.finset_prod {P : Measure Ω} [IsFiniteMeasure P]
    (s : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ s, AllFiniteLp P (f i)) :
    AllFiniteLp P (fun ω => ∏ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AllFiniteLp.const P 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem allFiniteLp_det [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsFiniteMeasure P]
    (M : Ω → Matrix ι ι ℂ) (hM : ∀ i j, AllFiniteLp P (fun ω => M ω i j)) :
    AllFiniteLp P (fun ω => (M ω).det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply AllFiniteLp.finset_sum
  intro σ _
  exact (AllFiniteLp.finset_prod Finset.univ (fun i ω => M ω (σ i) i)
    (fun i _ => hM (σ i) i)).const_mul _

theorem allFiniteLp_charpoly_coeff [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] (M : Ω → Matrix ι ι ℂ)
    (hM : ∀ i j, AllFiniteLp P (fun ω => M ω i j)) (k : ℕ) :
    AllFiniteLp P (fun ω => (M ω).charpoly.coeff k) := by
  classical
  by_cases hk : k ≤ Fintype.card ι
  · have heq (ω : Ω) := Matrix.charpoly_coeff_eq_sum_minors (M ω)
      (Fintype.card ι - k) (Nat.sub_le _ _)
    have hsub : Fintype.card ι - (Fintype.card ι - k) = k := Nat.sub_sub_self hk
    simp only [hsub] at heq
    simp_rw [heq]
    apply AllFiniteLp.const_mul
    apply AllFiniteLp.finset_sum
    intro s _
    exact allFiniteLp_det (fun ω => (M ω).submatrix (Subtype.val : s → ι) Subtype.val)
      (fun i j => hM i.val j.val)
  · have heq (ω : Ω) : (M ω).charpoly.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Matrix.charpoly_natDegree_eq_dim]
        exact lt_of_not_ge hk)
    simp_rw [heq]
    exact AllFiniteLp.const P 0

/-- Gaussian entry moments supply every coefficient moment of a deterministically
shifted matrix characteristic polynomial, without assumptions on entry
independence or the matrix norm. -/
theorem EllipticGaussian.allFiniteLp_charpoly_coeff
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (hX : EllipticGaussian P N s c X) (A : Mat N) (k : ℕ) :
    AllFiniteLp P (fun ω => (A + X ω).charpoly.coeff k) := by
  have := hX.isProbabilityMeasure
  apply HeatFlow.allFiniteLp_charpoly_coeff (fun ω => A + X ω)
  intro i j
  exact (AllFiniteLp.const P (A i j)).add (fun p hp => hX.memLp_entry p hp i j)

/-- Finite heat coefficients retain all finite moments. -/
theorem allFiniteLp_heat_coeff {P : Measure Ω} (N : Size) (t : ℂ)
    (q : Ω → Polynomial ℂ) (d : ℕ) (hdegree : ∀ ω, (q ω).natDegree ≤ d)
    (hcoeff : ∀ k, AllFiniteLp P (fun ω => (q ω).coeff k)) (k : ℕ) :
    AllFiniteLp P (fun ω => (heat N t (q ω)).coeff k) := by
  have heq (ω : Ω) := heat_eq_sum_range N t (q ω) (d / 2 + 1)
    (Nat.add_le_add_right (Nat.div_le_div_right (hdegree ω)) 1)
  simp_rw [heq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  apply AllFiniteLp.finset_sum
  intro j _
  apply AllFiniteLp.const_mul
  exact (hcoeff (k + 2 * j)).const_mul _

/-- Every coefficient of the actual heat-transformed shifted Gaussian
characteristic polynomial has all finite moments. -/
theorem EllipticGaussian.allFiniteLp_heat_charpoly_coeff
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (hX : EllipticGaussian P N s c X) (A : Mat N) (t : ℂ) (k : ℕ) :
    AllFiniteLp P (fun ω => (heat N t (A + X ω).charpoly).coeff k) := by
  apply allFiniteLp_heat_coeff N t _ (N : ℕ)
  · intro ω
    simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact le_rfl
  · exact hX.allFiniteLp_charpoly_coeff A


/-- Continuity on an almost-sure compact support gives an essentially bounded
function. Values outside the compact set need not be measurable. -/
theorem memLp_top_of_continuousOn_compact {E : Type*} [NormedAddCommGroup E]
    (α : Measure ℂ) {K : Set ℂ} (hK : IsCompact K) (hsupport : α Kᶜ = 0)
    {f : ℂ → E} (hf : ContinuousOn f K) : MemLp f ∞ α := by
  have hmem : ∀ᵐ z ∂α, z ∈ K := by
    rw [ae_iff]
    exact hsupport
  have hrestrict : α.restrict K = α := Measure.restrict_eq_self_of_ae_mem hmem
  have hsm : AEStronglyMeasurable f α := by
    rw [← hrestrict]
    exact hf.aestronglyMeasurable hK.measurableSet
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact memLp_top_of_bound hsm C (hmem.mono fun z hz => hC z hz)

/-- Coefficient L² and bounded degree imply joint evaluation L² when the spatial
measure is finite and concentrated on a compact set. No independence between
coefficients is needed. -/
theorem memLp_polynomial_eval_prod {P : Measure Ω} [IsFiniteMeasure P]
    (α : Measure ℂ) [IsFiniteMeasure α] {K : Set ℂ} (hK : IsCompact K)
    (hsupport : α Kᶜ = 0) (q : Ω → Polynomial ℂ) (d : ℕ)
    (hdegree : ∀ ω, (q ω).natDegree ≤ d)
    (hcoeff : ∀ k, MemLp (fun ω => (q ω).coeff k) 2 P) :
    MemLp (fun x : Ω × ℂ => (q x.1).eval x.2) 2 (P.prod α) := by
  have heq (x : Ω × ℂ) := Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (hdegree x.1)) x.2
  simp_rw [heq]
  apply memLp_finsetSum
  intro k _
  have hz : MemLp (fun z : ℂ => z ^ k) ∞ α :=
    memLp_top_of_continuousOn_compact α hK hsupport (continuous_id.pow k).continuousOn
  exact ((hcoeff k).comp_fst α).mul (hz.comp_snd P)

/-- The genuine weighted integrand is product-integrable from finite-degree
coefficient L². Continuity of the potential is needed only on the compact set
carrying the spatial measure. -/
theorem integrable_weighted_polynomial_eval_prod {P : Measure Ω} [IsFiniteMeasure P]
    (α : Measure ℂ) [IsFiniteMeasure α] {K : Set ℂ} (hK : IsCompact K)
    (hsupport : α Kᶜ = 0) (U : ℂ → ℝ) (hU : ContinuousOn U K)
    (q : Ω → Polynomial ℂ) (d N : ℕ) (hdegree : ∀ ω, (q ω).natDegree ≤ d)
    (hcoeff : ∀ k, MemLp (fun ω => (q ω).coeff k) 2 P) :
    Integrable (fun x : Ω × ℂ => ‖(q x.1).eval x.2‖ ^ 2 *
      Real.exp (-2 * (N : ℝ) * U x.2)) (P.prod α) := by
  have heval := memLp_polynomial_eval_prod α hK hsupport q d hdegree hcoeff
  have hsq : Integrable (fun x : Ω × ℂ => ‖(q x.1).eval x.2‖ ^ 2) (P.prod α) :=
    heval.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hw : MemLp (fun z => Real.exp (-2 * (N : ℝ) * U z)) ∞ α :=
    memLp_top_of_continuousOn_compact α hK hsupport
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hU))
  exact hsq.mul_of_top_left (hw.comp_snd P)

/-- Product integrability for the actual heat-transformed shifted Gaussian
characteristic polynomial. All coefficient moments are supplied by the Gaussian
law; there is no extra moment or integrability premise. -/
theorem EllipticGaussian.integrable_weighted_heat_charpoly_prod
    {P : Measure Ω} {N : Size} {s : ℝ} {c : ℂ} {X : Ω → Mat N}
    (hX : EllipticGaussian P N s c X) (A : Mat N) (t : ℂ)
    (α : Measure ℂ) [IsFiniteMeasure α] {K : Set ℂ} (hK : IsCompact K)
    (hsupport : α Kᶜ = 0) (U : ℂ → ℝ) (hU : ContinuousOn U K) :
    Integrable (fun x : Ω × ℂ =>
      ‖(heat N t (A + X x.1).charpoly).eval x.2‖ ^ 2 *
        Real.exp (-2 * ((N : ℕ) : ℝ) * U x.2)) (P.prod α) := by
  have := hX.isProbabilityMeasure
  apply integrable_weighted_polynomial_eval_prod α hK hsupport U hU
    (fun ω => heat N t (A + X ω).charpoly) (N : ℕ) (N : ℕ)
  · intro ω
    exact (natDegree_heat N t _).trans_le (by
      simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact le_rfl)
  · intro k
    exact hX.allFiniteLp_heat_charpoly_coeff A t k 2 (by norm_num)

/-- The product-integrability input to the conditional expected-norm estimate is automatic
for shifted Gaussian heat-characteristic polynomials on compact spatial
supports with continuous potential. -/
theorem weightedPolynomialProductIntegrable_gaussian_heat_charpoly
    (P : Measure Ω) (α : Measure ℂ) [IsFiniteMeasure α]
    {K : Set ℂ} (hK : IsCompact K) (hsupport : α Kᶜ = 0)
    (U : ℂ → ℝ) (hU : ContinuousOn U K)
    (s : ℕ → ℝ) (c t : ℕ → ℂ)
    (A : (n : ℕ) → Mat ⟨n + 1, Nat.succ_pos n⟩)
    (X : (n : ℕ) → Ω → Mat ⟨n + 1, Nat.succ_pos n⟩)
    (hX : ∀ n, EllipticGaussian P ⟨n + 1, Nat.succ_pos n⟩ (s n) (c n) (X n)) :
    WeightedPolynomialProductIntegrable P α U
      (heatCharpolySequence t (fun n ω => A n + X n ω)) := by
  intro n
  exact (hX n).integrable_weighted_heat_charpoly_prod (A n) (t n) α hK hsupport U hU


/-- Conditional zero convergence for the actual shifted Gaussian heat
characteristic polynomials, with all finite analytic prerequisites discharged.
Only the deterministic weighted criterion and the asymptotic marginal expected
bound remain mathematical inputs beyond the Gaussian/compact-support setup. -/
theorem ae_weakly_zeroMeasure_gaussian_heat_charpoly_of_pointwise_bound
    (P : Measure Ω) (α : Measure ℂ) [IsProbabilityMeasure α]
    {K : Set ℂ} (hK : IsCompact K) (hsupport : α Kᶜ = 0)
    (U : ℂ → ℝ) (hU : ContinuousOn U K) (μ : Measure ℂ)
    (hcriterion : WeightedZeroConvergenceCriterion α U μ)
    (s : ℕ → ℝ) (c t : ℕ → ℂ)
    (A : (n : ℕ) → Mat ⟨n + 1, Nat.succ_pos n⟩)
    (X : (n : ℕ) → Ω → Mat ⟨n + 1, Nat.succ_pos n⟩)
    (hX : ∀ n, EllipticGaussian P ⟨n + 1, Nat.succ_pos n⟩ (s n) (c n) (X n))
    (hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᵐ z ∂α,
      (∫ ω, ‖(heat ⟨n + 1, Nat.succ_pos n⟩ (t n) (A n + X n ω).charpoly).eval z‖ ^ 2 *
        Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * U z) ∂P) ≤ Real.exp (ε * (n : ℝ))) :
    ∀ᵐ ω ∂P, Weakly atTop (fun n =>
      zeroMeasure ⟨n + 1, Nat.succ_pos n⟩
        (heat ⟨n + 1, Nat.succ_pos n⟩ (t n) (A n + X n ω).charpoly)) μ := by
  have := (hX 0).isProbabilityMeasure
  exact ae_weakly_zeroMeasure_heat_charpoly_of_pointwise_weighted_integral_bound
    P α U μ hcriterion t (fun n ω => A n + X n ω)
    (weightedPolynomialProductIntegrable_gaussian_heat_charpoly P α hK hsupport U hU s c t A X hX)
    hpoint

end HeatFlow
