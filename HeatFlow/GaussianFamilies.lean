module

public import HeatFlow.GaussianAddition

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace HeatFlow

/-- The whole-family independence gives every source/left-perturbation marginal. -/
theorem SourcePerturbationsIndependent.indep_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y Z₀ Z₁ : RandomMatrixSequence Ω}
    (h : SourcePerturbationsIndependent P Y Z₀ Z₁) (N M : Size) :
    IndepFun (Y N) (Z₀ M) P :=
  h.comp (measurable_pi_apply N) ((measurable_pi_apply M).comp measurable_fst)

/-- No independence between the two perturbation families is imposed. -/
theorem SourcePerturbationsIndependent.indep_right {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y Z₀ Z₁ : RandomMatrixSequence Ω}
    (h : SourcePerturbationsIndependent P Y Z₀ Z₁) (N M : Size) :
    IndepFun (Y N) (Z₁ M) P :=
  h.comp (measurable_pi_apply N) ((measurable_pi_apply M).comp measurable_snd)

/-- The total covariance of the first source in Theorem 1.1 is `(s₀+s,d+κ₀)`. -/
theorem SourcePerturbationsIndependent.gaussian_add_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y Z₀ Z₁ : RandomMatrixSequence Ω}
    (h : SourcePerturbationsIndependent P Y Z₀ Z₁) (N : Size)
    {s₀ s : ℝ} {d κ₀ : ℂ} (hY : EllipticGaussian P N s₀ d (Y N))
    (hZ : EllipticGaussian P N s κ₀ (Z₀ N)) :
    EllipticGaussian P N (s₀ + s) (d + κ₀) (fun ω => Y N ω + Z₀ N ω) :=
  hY.add_of_indep hZ (h.indep_left N N)

/-- The second source has its own marginal law under arbitrary coupling with the first. -/
theorem SourcePerturbationsIndependent.gaussian_add_right {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y Z₀ Z₁ : RandomMatrixSequence Ω}
    (h : SourcePerturbationsIndependent P Y Z₀ Z₁) (N : Size)
    {s₀ s : ℝ} {d κ₁ : ℂ} (hY : EllipticGaussian P N s₀ d (Y N))
    (hZ : EllipticGaussian P N s κ₁ (Z₁ N)) :
    EllipticGaussian P N (s₀ + s) (d + κ₁) (fun ω => Y N ω + Z₁ N ω) :=
  hY.add_of_indep hZ (h.indep_right N N)

end HeatFlow
