module

public import HeatFlow.SchurEigenvalueOrder
public import HeatFlow.SchurChartImages

@[expose] public section
noncomputable section
open Matrix Polynomial Finset
namespace HeatFlow

/-- The roots multiset of a tuple's monic split polynomial is exactly its full ordered list. -/
theorem roots_prod_tuple_X_sub_C {n : ℕ} (a : Fin n → ℂ) :
    (∏ i, (X - Polynomial.C (a i))).roots = (List.ofFn a : Multiset ℂ) := by
  rw [Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C]
    simp [Fin.univ_val_map]
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _)

/-- The explicit lexicographic chamber satisfies the full finite Schur atlas receiver. -/
theorem strictlyOrderedSchurSpectrum_schurOrderedChamber (n : ℕ) :
    SchurOrderedChamber (strictlyOrderedSchurSpectrum n) where
  measurable := measurableSet_strictlyOrderedSchurSpectrum n
  injective := by
    intro a ha i j hij
    exact ha.injective (congrArg schurLexKey hij)
  unique := by
    intro a ha b hb hp
    have hr := congrArg Polynomial.roots hp
    rw [roots_prod_tuple_X_sub_C, roots_prod_tuple_X_sub_C] at hr
    exact orderedSchurSpectrum_eq_of_perm ha hb (Quotient.exact hr)
  available := by
    intro A hA
    obtain ⟨s⟩ := exists_unitarySchurCertificate n A
    let a : Fin n → ℂ := fun i => s.triangular i i
    have hi : Function.Injective a := by
      have hn : (List.ofFn a).Nodup := by
        simpa only [s.roots_eq, Fin.univ_val_map, Multiset.coe_nodup] using hA
      exact List.nodup_ofFn.mp hn
    refine ⟨a ∘ schurSortingPermutation a, schurSortingPermutation_sorted a hi, ?_⟩
    exact s.charpoly_eq.trans (Equiv.prod_comp (schurSortingPermutation a)
      (fun z => X - Polynomial.C (a z))).symm

end HeatFlow
