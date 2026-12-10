module

public import HeatFlow.GaussianIntegrability
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace HeatFlow

/-- Reassemble the flat entry array as a matrix, preserving the underlying real linear law. -/
def matrixOfEntryArrayRealCLM (N : Size) :
    ((Fin (N : ℕ) × Fin (N : ℕ)) → ℂ) →L[ℝ] Mat N where
  toFun a i j := a (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

/-- Independent complex entries, each Gaussian over the reals, are jointly real Gaussian. -/
theorem Ginibre.isGaussian_matrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {G : Ω → Mat N} (h : Ginibre P N G) :
    IsGaussian (P.map G) := by
  have hg (ij : Fin (N : ℕ) × Fin (N : ℕ)) :
      HasGaussianLaw (fun ω => G ω ij.1 ij.2) P := by
    exact ⟨h.measurable.eval_matrix.aemeasurable, h.entry_real_gaussian ij.1 ij.2⟩
  have hall := iIndepFun.hasGaussianLaw hg h.independent_entries
  have hout := HasGaussianLaw.map_of_measurable (matrixOfEntryArrayRealCLM N) hall
    (matrixOfEntryArrayRealCLM N).continuous.measurable
  exact hout.isGaussian_map

private theorem integral_mul_star_self {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℂ) :
    (∫ ω, f ω * star (f ω) ∂P) = Complex.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have hpoint (ω : Ω) : f ω * star (f ω) = ((‖f ω‖ ^ 2 : ℝ) : ℂ) := by
    have hz : f ω * star (f ω) = (Complex.normSq (f ω) : ℂ) := Complex.mul_conj (f ω)
    rw [Complex.normSq_eq_norm_sq] at hz
    exact hz
  simp_rw [hpoint]
  exact integral_complex_ofReal (f := fun ω => ‖f ω‖ ^ 2) (μ := P)

/-- The corollary's entrywise Ginibre contract gives the matrix Gaussian contract at `(1,0)`. -/
theorem Ginibre.toEllipticGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {G : Ω → Mat N} (h : Ginibre P N G) :
    EllipticGaussian P N 1 0 G where
  measurable := h.measurable
  jointly_real_gaussian := h.isGaussian_matrix
  centered := h.centered
  covariance i j k l := by
    by_cases he : (i, j) = (k, l)
    · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      rw [integral_mul_star_self P (fun ω => G ω i j), h.variance i j]
      simp
    · have hi : IndepFun (fun ω => G ω i j) (fun ω => star (G ω k l)) P :=
        (h.independent_entries.indepFun he).comp measurable_id Complex.continuous_conj.measurable
      have hz : (∫ ω, G ω i j * star (G ω k l) ∂P) = 0 := by
        rw [hi.integral_fun_mul_eq_mul_integral
          h.measurable.eval_matrix.aestronglyMeasurable
          (Complex.continuous_conj.measurable.comp h.measurable.eval_matrix).aestronglyMeasurable,
          h.centered, zero_mul]
      rw [hz]
      by_cases hik : i = k <;> by_cases hjl : j = l <;> simp_all
  pseudocovariance i j k l := by
    simp only [zero_div, zero_mul]
    by_cases he : (i, j) = (k, l)
    · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      simpa only [pow_two] using h.pseudocovariance i j
    · have hi : IndepFun (fun ω => G ω i j) (fun ω => G ω k l) P :=
        h.independent_entries.indepFun he
      rw [hi.integral_fun_mul_eq_mul_integral
        h.measurable.eval_matrix.aestronglyMeasurable h.measurable.eval_matrix.aestronglyMeasurable,
        h.centered, zero_mul]

end HeatFlow
