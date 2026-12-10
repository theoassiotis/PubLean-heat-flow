module

public import HeatFlow.EllipticActualEigenvalueLaw
public import HeatFlow.EllipticCharpolyKernelMoment
public import HeatFlow.HeatHermiteMehler
public import HeatFlow.HeatCharpolyMeasurable

@[expose] public section
noncomputable section

open MeasureTheory Polynomial
open scoped BigOperators

namespace HeatFlow

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem eval_charpoly_eq_prod_of_roots {N : Size} (A : Mat N)
    {e : Fin (N : ℕ) → ℂ} (h : A.charpoly.roots = Finset.univ.val.map e) (z : ℂ) :
    A.charpoly.eval z = ∏ i, (z - e i) := by
  rw [(IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic (Matrix.charpoly_monic A), h,
    Multiset.map_map]
  rfl

/-- The joint map evaluating the squared characteristic polynomial is measurable. -/
theorem EllipticGaussian.measurable_charpoly_eval_norm_sq {P : Measure Ω} {N : Size}
    {v : ℝ} {c : ℂ} {A : Ω → Mat N} (hA : EllipticGaussian P N v c A) :
    Measurable (fun p : Ω × ℂ => ‖(A p.1).charpoly.eval p.2‖ ^ 2) := by
  have h := (hA.measurable_heat_charpoly_eval_prod (0 : Mat N) 0).norm.pow_const 2
  simpa only [zero_add, heat_zero_time] using h

private theorem integrable_and_integral_of_ae_comp_eq {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {s : X → Y} {e : X → Z}
    (hs : MeasurePreserving s μ ν) (he : Measurable e)
    {f : Y → ℝ} (hf : Measurable f) {g : Z → ℝ} (hg : Integrable g (μ.map e))
    (h : g ∘ e =ᵐ[μ] f ∘ s) :
    Integrable f ν ∧ (∫ y, f y ∂ν) = ∫ z, g z ∂μ.map e := by
  have hcomp : Integrable (f ∘ s) μ := (hg.comp_measurable he).congr h
  have hmap : Integrable f (μ.map s) :=
    (integrable_map_measure hf.aestronglyMeasurable hs.measurable.aemeasurable).mpr hcomp
  refine ⟨hs.map_eq ▸ hmap, ?_⟩
  calc
    _ = ∫ x, (f ∘ s) x ∂μ := by
      change _ = ∫ x, f (s x) ∂μ
      rw [← integral_map hs.measurable.aemeasurable hf.aestronglyMeasurable, hs.map_eq]
    _ = ∫ x, (g ∘ e) x ∂μ := integral_congr_ae h.symm
    _ = _ := (integral_map he.aemeasurable hg.aestronglyMeasurable).symm

/-- The exact squared characteristic-polynomial moment (35), on the actual
matrix law and with its integrability discharged. -/
theorem EllipticGaussian.charpoly_secondMoment {P : Measure Ω} {N : Size}
    {c : ℂ} {A : Ω → Mat N} (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1) (z : ℂ) :
    Integrable (fun ω => ‖(A ω).charpoly.eval z‖ ^ 2) P ∧
      (∫ ω, ‖(A ω).charpoly.eval z‖ ^ 2 ∂P) =
        ellipticHermiteNormSq N (N : ℕ) * ∑ k : Fin ((N : ℕ) + 1),
          ‖(heatHermite N c k).eval z‖ ^ 2 / ellipticHermiteNormSq N k := by
  obtain ⟨e, he, hr, hμ⟩ := hA.exists_eigenvalueLaw_uniformPermutation_prod hc
  let U := Equiv.Perm (Fin (N : ℕ))
  let μ := (uniformSchurPermutationMeasure (N : ℕ)).prod P
  let sample (p : U × Ω) := e p.2 ∘ p.1.symm
  let g (y : Fin (N : ℕ) → ℂ) := ‖∏ i, (z - y i)‖ ^ 2
  let f (ω : Ω) := ‖(A ω).charpoly.eval z‖ ^ 2
  have hsample : Measurable sample := (measurable_schurUniformPermutationSample _).comp
    (measurable_fst.prodMk (he.comp measurable_snd))
  have hf : Measurable f :=
    hA.measurable_charpoly_eval_norm_sq.comp (measurable_id.prodMk measurable_const)
  have hprod : g ∘ sample =ᵐ[μ] f ∘ Prod.snd := by
    filter_upwards [hr] with p hp
    exact congrArg (fun x : ℂ => ‖x‖ ^ 2) (eval_charpoly_eq_prod_of_roots (A p.2) hp z).symm
  have hI : Integrable g (μ.map sample) := by
    rw [show μ.map sample = ellipticPolynomialEnsemble N c from hμ]
    exact integrable_ellipticEnsemble_charpoly_norm_sq N c z
  let _ : IsProbabilityMeasure (P.map A) :=
    hA.map_eq_finiteEllipticGaussianLaw.symm ▸ finiteEllipticGaussianLaw_probability N 1 c
  let _ : IsProbabilityMeasure P :=
    Measure.isProbabilityMeasure_of_map (μ := P) (f := A) hA.measurable.aemeasurable
  have hsnd : MeasurePreserving (Prod.snd : U × Ω → Ω) μ P :=
    measurePreserving_snd (μ := uniformSchurPermutationMeasure (N : ℕ)) (ν := P)
  obtain ⟨hi, heq⟩ := integrable_and_integral_of_ae_comp_eq hsnd hsample hf hI hprod
  refine ⟨hi, heq.trans ?_⟩
  rw [show μ.map sample = ellipticPolynomialEnsemble N c from hμ]
  exact integral_ellipticEnsemble_charpoly_norm_sq N c hc z

/-- Equation (36) for the strict elliptic Gaussian contract. -/
theorem EllipticGaussian.charpoly_secondMoment_le_mehler {P : Measure Ω} {N : Size}
    {c : ℂ} {A : Ω → Mat N} (hA : EllipticGaussian P N 1 c A) (hc : ‖c‖ < 1) (z : ℂ) :
    (∫ ω, ‖(A ω).charpoly.eval z‖ ^ 2 ∂P) ≤
      ellipticHermiteNormSq N (N : ℕ) * (Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ *
        Real.exp ((N : ℝ) * ellipticScalarQuadratic 1 c 0 z) := by
  rw [(hA.charpoly_secondMoment hc z).2, mul_assoc]
  have hsum : (∑ k : Fin ((N : ℕ) + 1),
      ‖(heatHermite N c k).eval z‖ ^ 2 / ellipticHermiteNormSq N k) =
      ∑ k ∈ Finset.range ((N : ℕ) + 1),
        ‖(heatHermite N c k).eval z‖ ^ 2 / ellipticHermiteNormSq N k :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      ‖(heatHermite N c k).eval z‖ ^ 2 / ellipticHermiteNormSq N k) _
  rw [hsum]
  exact mul_le_mul_of_nonneg_left
    (sum_heatHermite_diagonal_le_mehler N c hc z ((N : ℕ) + 1))
    (ellipticHermiteNormSq_pos N (N : ℕ)).le

end HeatFlow
