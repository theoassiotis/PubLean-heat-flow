module

public import HeatFlow.GaussianCoordinateHeat
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Data.Fintype.Option

@[expose] public section
noncomputable section

open MeasureTheory MvPolynomial

namespace HeatFlow

private theorem eval_ne_zero_measurableSet {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℂ) :
    MeasurableSet {x : ι → ℂ | MvPolynomial.eval x p ≠ 0} :=
  (isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const).measurableSet

/-- A nonzero complex multivariate polynomial vanishes on a product Lebesgue null set.
The proof freezes one variable at a time and uses the finite univariate root set. -/
theorem ae_mvPolynomial_eval_ne_zero_volume {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    ∀ᵐ x : ι → ℂ ∂volume, MvPolynomial.eval x p ≠ 0 := by
  classical
  revert p
  refine Fintype.induction_empty_option
    (P := fun α _ => ∀ p : MvPolynomial α ℂ, p ≠ 0 →
      ∀ᵐ x : α → ℂ ∂volume, MvPolynomial.eval x p ≠ 0)
    ?_ ?_ ?_ ι
  · intro α β _ e ih p hp
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    let f := MeasurableEquiv.piCongrLeft (fun _ : β => ℂ) e
    have hf := volume_measurePreserving_piCongrLeft (fun _ : β => ℂ) e
    let q : MvPolynomial α ℂ := MvPolynomial.rename e.symm p
    have hq : q ≠ 0 := by
      intro h
      apply hp
      exact (MvPolynomial.renameEquiv ℂ e.symm).injective (h.trans (map_zero _).symm)
    rw [← hf.map_eq, ae_map_iff hf.measurable.aemeasurable (eval_ne_zero_measurableSet p)]
    filter_upwards [ih q hq] with x hx
    change MvPolynomial.eval (f x) p ≠ 0
    have he : f x = x ∘ e.symm := by
      funext b
      obtain ⟨a, rfl⟩ := e.surjective b
      simpa only [Function.comp_apply, e.symm_apply_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : β => ℂ) e x a
    rw [he]
    simpa only [q, MvPolynomial.eval_rename] using hx
  · intro p hp
    apply Filter.Eventually.of_forall
    intro x
    have hinj : Function.Injective (MvPolynomial.aeval x : MvPolynomial PEmpty ℂ →ₐ[ℂ] ℂ) :=
      MvPolynomial.aeval_injective_iff_of_isEmpty.mpr (by
        simpa only [Algebra.algebraMap_self, RingHom.coe_id] using Function.injective_id)
    rw [← MvPolynomial.aeval_eq_eval]
    intro hz
    exact hp (hinj (hz.trans (map_zero _).symm))
  · intro α _ ih p hp
    let q := MvPolynomial.optionEquivLeft ℂ α p
    have hq : q ≠ 0 := by
      intro h
      apply hp
      exact (MvPolynomial.optionEquivLeft ℂ α).injective (h.trans (map_zero _).symm)
    have hcoeff : q.coeff q.natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hq
    let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option α => ℂ)).symm
    have hm : ((volume : Measure (α → ℂ)).prod (volume : Measure ℂ)).map e =
        (volume : Measure (Option α → ℂ)) :=
      Measure.pi_map_piOptionEquivProd (fun _ : Option α => (volume : Measure ℂ))
    have hmset : MeasurableSet {x : (α → ℂ) × ℂ | MvPolynomial.eval (e x) p ≠ 0} :=
      e.measurable (eval_ne_zero_measurableSet p)
    rw [← hm, ae_map_iff e.measurable.aemeasurable (eval_ne_zero_measurableSet p),
      Measure.ae_prod_iff_ae_ae hmset]
    filter_upwards [ih (q.coeff q.natDegree) hcoeff] with y hy
    have hr : coordinatePolynomial p y ≠ 0 := by
      intro h
      have hz := congrArg (fun r : Polynomial ℂ => r.coeff q.natDegree) h
      rw [Polynomial.coeff_zero] at hz
      exact hy (by simpa only [coordinatePolynomial, Polynomial.coeff_map, q] using hz)
    have hn : ∀ᵐ z : ℂ ∂volume, (coordinatePolynomial p y).eval z ≠ 0 := by
      rw [ae_iff]
      simpa only [not_ne_iff, Polynomial.IsRoot] using
        (Polynomial.finite_setOfPred_isRoot hr).measure_zero (volume : Measure ℂ)
    filter_upwards [hn] with z hz
    have hh : e (y,z) = fun i : Option α => i.elim z y := by
      funext i
      cases i <;> rfl
    rw [hh, eval_eq_coordinatePolynomial_eval]
    exact hz

end HeatFlow
