module

public import HeatFlow.GaussianProductSmoothStein
public import Mathlib.Logic.Equiv.Option

/-! Smooth Stein in any coordinate of the actual finite standard real Gaussian product.
The literal section derivative, exponential growth, and global integrability hypotheses
are retained. No nonlinear concentration estimate is claimed. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace HeatFlow

/-- Gaussian integration by parts in an arbitrary finite coordinate, stated using updates. -/
theorem integral_gaussianReal_pi_coordinate_smooth_stein {ι : Type*}
    [Fintype ι] [DecidableEq ι] (i : ι) (f df : (ι → ℝ) → ℝ)
    (hd : ∀ (y : ι → ℝ) (x : ℝ),
      HasDerivAt (fun t => f (Function.update y i t)) (df (Function.update y i x)) x)
    (hm : Measurable df)
    (hb : ∀ y : ι → ℝ, ∃ (C a : ℝ), 0 ≤ C ∧
      (∀ x : ℝ, |f (Function.update y i x)| ≤ C * Real.exp (a * |x|)) ∧
      (∀ x : ℝ, |df (Function.update y i x)| ≤ C * Real.exp (a * |x|)))
    (hi₁ : Integrable df (Measure.pi (fun _ : ι => gaussianReal 0 1)))
    (hi₂ : Integrable (fun x : ι → ℝ => x i * f x)
      (Measure.pi (fun _ : ι => gaussianReal 0 1))) :
    (∫ x, df x ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) =
      ∫ x : ι → ℝ, x i * f x ∂Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  let e := Equiv.optionSubtypeNe i
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 1) e
  change MeasurePreserving E (Measure.pi (fun _ : Option {j : ι // j ≠ i} => gaussianReal 0 1))
    (Measure.pi (fun _ : ι => gaussianReal 0 1)) at hmp
  have he (x : Option {j : ι // j ≠ i} → ℝ) (k : Option {j : ι // j ≠ i}) :
      E x (e k) = x k := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e x k
  have hnone (x : Option {j : ι // j ≠ i} → ℝ) : E x i = x none := by
    exact he x none
  have hsection (y : {j : ι // j ≠ i} → ℝ) (t : ℝ) :
      E (fun k => k.elim t y) = Function.update (E (fun k => k.elim 0 y)) i t := by
    funext j
    obtain ⟨k, rfl⟩ := e.surjective j
    cases k with
    | none =>
      change E (fun k => k.elim t y) i = Function.update (E (fun k => k.elim 0 y)) i t i
      rw [hnone, Function.update_self]
      rfl
    | some k =>
      change E (fun k => k.elim t y) k.val = Function.update (E (fun k => k.elim 0 y)) i t k.val
      rw [Function.update_of_ne k.property]
      change E (fun k => k.elim t y) (e (some k)) = E (fun k => k.elim 0 y) (e (some k))
      rw [he, he]
      rfl
  have hd' (y : {j : ι // j ≠ i} → ℝ) (x : ℝ) :
      HasDerivAt (fun t => (f ∘ E) (fun k => k.elim t y))
        ((df ∘ E) (fun k => k.elim x y)) x := by
    change HasDerivAt (fun t => f (E (fun k => k.elim t y)))
      (df (E (fun k => k.elim x y))) x
    rw [show (fun t => f (E (fun k => k.elim t y))) =
      (fun t => f (Function.update (E (fun k => k.elim 0 y)) i t)) from
        funext fun t => congrArg f (hsection y t), hsection y x]
    exact hd _ x
  have hb' (y : {j : ι // j ≠ i} → ℝ) : ∃ C a : ℝ, 0 ≤ C ∧
      (∀ x : ℝ, |(f ∘ E) (fun k => k.elim x y)| ≤ C * Real.exp (a * |x|)) ∧
      (∀ x : ℝ, |(df ∘ E) (fun k => k.elim x y)| ≤ C * Real.exp (a * |x|)) := by
    obtain ⟨C, a, hC, hF, hD⟩ := hb (E (fun k => k.elim 0 y))
    refine ⟨C, a, hC, ?_, ?_⟩
    · intro x
      change |f (E (fun k => k.elim x y))| ≤ _
      rw [hsection y x]
      exact hF x
    · intro x
      change |df (E (fun k => k.elim x y))| ≤ _
      rw [hsection y x]
      exact hD x
  have h₁ : Integrable (df ∘ E)
      (Measure.pi (fun _ : Option {j : ι // j ≠ i} => gaussianReal 0 1)) :=
    hmp.integrable_comp_of_integrable hi₁
  have h₂ : Integrable (fun x : Option {j : ι // j ≠ i} → ℝ => x none * (f ∘ E) x)
      (Measure.pi (fun _ : Option {j : ι // j ≠ i} => gaussianReal 0 1)) := by
    simpa only [Function.comp_def, hnone] using hmp.integrable_comp_of_integrable hi₂
  have hs := integral_gaussianReal_pi_option_smooth_stein (f ∘ E) (df ∘ E) hd'
    (hm.comp E.measurable) hb' h₁ h₂
  have hdf := hmp.integral_comp' df
  have hf := hmp.integral_comp' (fun x : ι → ℝ => x i * f x)
  simp only [Function.comp_def, hnone] at hs hdf hf
  exact hdf.symm.trans (hs.trans hf)

end HeatFlow
