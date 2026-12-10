module

public import HeatFlow.GaussianIntegrability
public import Mathlib.Probability.Independence.Integration

import Mathlib.Tactic.Ring

/-! Addition of independent elliptic Gaussian matrices, including degenerate covariances.
Independence is imposed only on the two matrices being added. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace HeatFlow

private theorem measurable_matrix_add {Ω : Type*} [MeasurableSpace Ω] {N : Size}
    {X Y : Ω → Mat N} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun ω => X ω + Y ω) :=
  Measurable.of_eval_matrix _ fun _ _ => hX.eval_matrix.add hY.eval_matrix

private theorem integral_add_mul_add {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f g a b : Ω → ℂ)
    (hfa : Integrable (f * a) P) (hga : Integrable (g * a) P)
    (hfb : Integrable (f * b) P) (hgb : Integrable (g * b) P) :
    (∫ ω, (f ω + g ω) * (a ω + b ω) ∂P) =
      ((∫ ω, f ω * a ω ∂P) + ∫ ω, g ω * a ω ∂P) +
        ((∫ ω, f ω * b ω ∂P) + ∫ ω, g ω * b ω ∂P) := by
  simp only [add_mul, mul_add]
  rw [integral_add
    (f := fun ω => f ω * a ω + g ω * a ω)
    (g := fun ω => f ω * b ω + g ω * b ω) (hfa.add hga) (hfb.add hgb),
    integral_add (f := fun ω => f ω * a ω) (g := fun ω => g ω * a ω) hfa hga,
    integral_add (f := fun ω => f ω * b ω) (g := fun ω => g ω * b ω) hfb hgb]

private theorem integral_add_mul_star_add {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f g a b : Ω → ℂ)
    (hfa : Integrable (f * star a) P) (hga : Integrable (g * star a) P)
    (hfb : Integrable (f * star b) P) (hgb : Integrable (g * star b) P) :
    (∫ ω, (f ω + g ω) * star (a ω + b ω) ∂P) =
      ((∫ ω, f ω * star (a ω) ∂P) + ∫ ω, g ω * star (a ω) ∂P) +
        ((∫ ω, f ω * star (b ω) ∂P) + ∫ ω, g ω * star (b ω) ∂P) := by
  simp only [star_add]
  exact integral_add_mul_add P f g (star a) (star b) hfa hga hfb hgb

/-- Independent centered matrix entries have zero mixed unconjugated moment. -/
theorem EllipticGaussian.integral_entry_mul_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s₁ s₂ : ℝ} {c₁ c₂ : ℂ} {X Y : Ω → Mat N}
    (hX : EllipticGaussian P N s₁ c₁ X) (hY : EllipticGaussian P N s₂ c₂ Y)
    (hind : IndepFun X Y P) (i j k l : Fin (N : ℕ)) :
    (∫ ω, X ω i j * Y ω k l ∂P) = 0 := by
  have hentry : IndepFun (fun ω => X ω i j) (fun ω => Y ω k l) P :=
    hind.comp Matrix.measurable_apply Matrix.measurable_apply
  rw [hentry.integral_fun_mul_eq_mul_integral
    hX.measurable.eval_matrix.aestronglyMeasurable
    hY.measurable.eval_matrix.aestronglyMeasurable, hX.centered, zero_mul]

/-- Independent centered matrix entries have zero mixed conjugated moment. -/
theorem EllipticGaussian.integral_entry_mul_star_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s₁ s₂ : ℝ} {c₁ c₂ : ℂ} {X Y : Ω → Mat N}
    (hX : EllipticGaussian P N s₁ c₁ X) (hY : EllipticGaussian P N s₂ c₂ Y)
    (hind : IndepFun X Y P) (i j k l : Fin (N : ℕ)) :
    (∫ ω, X ω i j * star (Y ω k l) ∂P) = 0 := by
  have hentry : IndepFun (fun ω => X ω i j) (fun ω => star (Y ω k l)) P :=
    hind.comp Matrix.measurable_apply (Complex.continuous_conj.measurable.comp Matrix.measurable_apply)
  rw [hentry.integral_fun_mul_eq_mul_integral
    hX.measurable.eval_matrix.aestronglyMeasurable
    (Complex.continuous_conj.measurable.comp hY.measurable.eval_matrix).aestronglyMeasurable,
    hX.centered, zero_mul]

/-- The sum is jointly real Gaussian. Testing real continuous linear forms avoids
choosing a norm for the matrix space. -/
theorem EllipticGaussian.isGaussian_add_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s₁ s₂ : ℝ} {c₁ c₂ : ℂ} {X Y : Ω → Mat N}
    (hX : EllipticGaussian P N s₁ c₁ X) (hY : EllipticGaussian P N s₂ c₂ Y)
    (hind : IndepFun X Y P) : IsGaussian (P.map (fun ω => X ω + Y ω)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsGaussian (P.map X) := hX.jointly_real_gaussian
  have : IsGaussian (P.map Y) := hY.jointly_real_gaussian
  apply isGaussian_of_isGaussian_map
  intro L
  have hx : IsGaussian (P.map (L ∘ X)) := by
    rw [← Measure.map_map L.continuous.measurable hX.measurable]
    exact isGaussian_map_of_measurable L.continuous.measurable
  have hy : IsGaussian (P.map (L ∘ Y)) := by
    rw [← Measure.map_map L.continuous.measurable hY.measurable]
    exact isGaussian_map_of_measurable L.continuous.measurable
  have hindL : IndepFun (L ∘ X) (L ∘ Y) P :=
    hind.comp L.continuous.measurable L.continuous.measurable
  rw [Measure.map_map L.continuous.measurable (measurable_matrix_add hX.measurable hY.measurable)]
  simp only [Function.comp_def, map_add]
  change IsGaussian (P.map ((L ∘ X) + (L ∘ Y)))
  rw [hindL.map_add_eq_map_conv_map (L.continuous.measurable.comp hX.measurable)
    (L.continuous.measurable.comp hY.measurable)]
  infer_instance

/-- Independent elliptic Gaussian matrices add their variance and pseudocovariance parameters. -/
theorem EllipticGaussian.add_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Size} {s₁ s₂ : ℝ} {c₁ c₂ : ℂ} {X Y : Ω → Mat N}
    (hX : EllipticGaussian P N s₁ c₁ X) (hY : EllipticGaussian P N s₂ c₂ Y)
    (hind : IndepFun X Y P) :
    EllipticGaussian P N (s₁ + s₂) (c₁ + c₂) (fun ω => X ω + Y ω) where
  measurable := measurable_matrix_add hX.measurable hY.measurable
  jointly_real_gaussian := hX.isGaussian_add_of_indep hY hind
  centered i j := by
    change (∫ ω, X ω i j + Y ω i j ∂P) = 0
    rw [integral_add (hX.integrable_entry i j) (hY.integrable_entry i j),
      hX.centered, hY.centered, add_zero]
  covariance i j k l := by
    change (∫ ω, (X ω i j + Y ω i j) * star (X ω k l + Y ω k l) ∂P) = _
    have hXX := hX.integrable_entry_mul_star i j k l
    have hXY := (hX.memLp_entry 2 (by simp) i j).integrable_mul
      (hY.memLp_entry 2 (by simp) k l).star
    have hYX := (hY.memLp_entry 2 (by simp) i j).integrable_mul
      (hX.memLp_entry 2 (by simp) k l).star
    have hYY := hY.integrable_entry_mul_star i j k l
    rw [integral_add_mul_star_add P (fun ω => X ω i j) (fun ω => Y ω i j)
      (fun ω => X ω k l) (fun ω => Y ω k l) hXX hYX hXY hYY,
      hX.covariance, hY.covariance,
      hX.integral_entry_mul_star_of_indep hY hind,
      hY.integral_entry_mul_star_of_indep hX hind.symm]
    simp only [Complex.ofReal_add]
    ring
  pseudocovariance i j k l := by
    change (∫ ω, (X ω i j + Y ω i j) * (X ω k l + Y ω k l) ∂P) = _
    have hXX := hX.integrable_entry_mul i j k l
    have hXY := (hX.memLp_entry 2 (by simp) i j).integrable_mul
      (hY.memLp_entry 2 (by simp) k l)
    have hYX := (hY.memLp_entry 2 (by simp) i j).integrable_mul
      (hX.memLp_entry 2 (by simp) k l)
    have hYY := hY.integrable_entry_mul i j k l
    rw [integral_add_mul_add P (fun ω => X ω i j) (fun ω => Y ω i j)
      (fun ω => X ω k l) (fun ω => Y ω k l) hXX hYX hXY hYY,
      hX.pseudocovariance, hY.pseudocovariance,
      hX.integral_entry_mul_of_indep hY hind,
      hY.integral_entry_mul_of_indep hX hind.symm]
    ring

end HeatFlow
