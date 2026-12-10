module

public import OV.GaussianHermitianCoordinates

/-! # Grouping independent coordinates into independent blocks -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace OV.Series

/-- The converse grouping operation to Mathlib's `iIndepFun_uncurry`.
This is used to group the (i,j) and (j,i) Gaussian entries when constructing
independent upper-triangular Hermitian coordinates. -/
theorem iIndepFun_curry {I Ω S : Type*} {J : I → Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (i : I) → J i → Ω → S) (hm : ∀ i j, Measurable (X i j))
    (hi : iIndepFun (fun (p : (i : I) × J i) s => X p.1 p.2 s) μ) :
    iIndepFun (fun i s j => X i j s) μ := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => Measurable.of_eval (hm i))).mpr
  have ht := hi.map_fun_eq_infinitePi_map (fun (p : (i : I) × J i) => hm p.1 p.2)
  have he : μ.map (fun s i j => X i j s) =
      (μ.map (fun s (p : (i : I) × J i) => X p.1 p.2 s)).map
        (MeasurableEquiv.piCurry (fun _ _ => S)) := by
    rw [Measure.map_map (MeasurableEquiv.piCurry _).measurable
      (Measurable.of_eval (fun p => hm p.1 p.2))]
    rfl
  rw [he, ht, Measure.infinitePi_map_piCurry (fun i j => μ.map (X i j))]
  congr 1
  funext i
  have hfix : iIndepFun (X i) μ :=
    hi.precomp (g := Sigma.mk i) sigma_mk_injective
  exact (hfix.map_fun_eq_infinitePi_map (hm i)).symm

end OV.Series
