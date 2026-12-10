module

public import HeatFlow.GaussianRealSmoothStein
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace HeatFlow

private theorem integral_gaussianReal_pi_option_eq_prod {ι : Type*} [Fintype ι]
    (f : (Option ι → ℝ) → ℝ) :
    (∫ x, f x ∂Measure.pi (fun _ : Option ι => gaussianReal 0 1)) =
      ∫ y : (ι → ℝ) × ℝ, f (fun i => i.elim y.2 y.1)
        ∂(Measure.pi (fun _ : ι => gaussianReal 0 1)).prod (gaussianReal 0 1) := by
  let μ : Option ι → Measure ℝ := fun _ => gaussianReal 0 1
  change (∫ x, f x ∂Measure.pi μ) = _
  rw [← Measure.pi_map_piOptionEquivProd μ, integral_map_equiv]
  have hs (y : (ι → ℝ) × ℝ) :
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)).symm y =
        (fun i => i.elim y.2 y.1) := by
    funext i
    cases i <;> rfl
  simp only [hs, μ]

private theorem integrable_gaussianReal_pi_option_iff {ι : Type*} [Fintype ι]
    (f : (Option ι → ℝ) → ℝ) :
    Integrable f (Measure.pi (fun _ : Option ι => gaussianReal 0 1)) ↔
      Integrable (fun y : (ι → ℝ) × ℝ => f (fun i => i.elim y.2 y.1))
        ((Measure.pi (fun _ : ι => gaussianReal 0 1)).prod (gaussianReal 0 1)) := by
  let μ : Option ι → Measure ℝ := fun _ => gaussianReal 0 1
  change Integrable f (Measure.pi μ) ↔ _
  rw [← Measure.pi_map_piOptionEquivProd μ]
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)
  change Integrable f (Measure.map e.symm ((Measure.pi fun _ : ι => gaussianReal 0 1).prod
    (gaussianReal 0 1))) ↔ _
  rw [integrable_map_equiv]
  have he (y : (ι → ℝ) × ℝ) : e.symm y = (fun i => i.elim y.2 y.1) := by
    funext i
    cases i <;> rfl
  rw [show f ∘ (e.symm : ((ι → ℝ) × ℝ) → (Option ι → ℝ)) =
    (fun y : (ι → ℝ) × ℝ => f (fun i => i.elim y.2 y.1)) from
      funext fun y => congrArg f (he y)]

/-- Gaussian integration by parts in one coordinate of an actual finite
product law. Global integrability permits Fubini, and only each fixed section
needs the stated exponential growth bound. -/
theorem integral_gaussianReal_pi_option_smooth_stein {ι : Type*} [Fintype ι]
    (f df : (Option ι → ℝ) → ℝ)
    (hd : ∀ (y : ι → ℝ) (x : ℝ), HasDerivAt (fun t => f (fun i => i.elim t y))
      (df (fun i => i.elim x y)) x)
    (hm : Measurable df)
    (hb : ∀ y : ι → ℝ, ∃ (C a : ℝ), 0 ≤ C ∧
      (∀ x : ℝ, |f (fun i => i.elim x y)| ≤ C * Real.exp (a * |x|)) ∧
      (∀ x : ℝ, |df (fun i => i.elim x y)| ≤ C * Real.exp (a * |x|)))
    (hi₁ : Integrable df (Measure.pi (fun _ : Option ι => gaussianReal 0 1)))
    (hi₂ : Integrable (fun x : Option ι → ℝ => x none * f x)
      (Measure.pi (fun _ : Option ι => gaussianReal 0 1))) :
    (∫ x, df x ∂Measure.pi (fun _ : Option ι => gaussianReal 0 1)) =
      ∫ x : Option ι → ℝ, x none * f x ∂Measure.pi (fun _ : Option ι => gaussianReal 0 1) := by
  rw [integral_gaussianReal_pi_option_eq_prod df,
    integral_gaussianReal_pi_option_eq_prod (fun x => x none * f x)]
  have h₁ := (integrable_gaussianReal_pi_option_iff df).1 hi₁
  have h₂ := (integrable_gaussianReal_pi_option_iff (fun x => x none * f x)).1 hi₂
  rw [integral_prod _ h₁, integral_prod _ h₂]
  apply integral_congr_ae
  filter_upwards with y
  obtain ⟨C, a, hC, h₀, h₁⟩ := hb y
  have hmy : Measurable (fun t : ℝ => df (fun i => i.elim t y)) := by
    apply hm.comp
    apply Measurable.of_eval
    intro i
    cases i <;> simp only [Option.elim_none, Option.elim_some]
    · exact measurable_id
    · exact measurable_const
  exact (integral_gaussianReal_standard_smooth_stein (fun x => f (fun i => i.elim x y))
    (fun x => df (fun i => i.elim x y)) (hd y) hmy hC h₀ h₁).2.2

end HeatFlow
