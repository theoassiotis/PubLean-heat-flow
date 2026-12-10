module

public import OV.EnsembleLaws

/-! # Sections 3.2 and 4.2: Hua–Pickrell and inverse-Laguerre limits

All density normalization/consistency facts are explicit finite-dimensional
inputs. Analytic convergence, positivity, and the beta=2 matrix lift are proved.
No stochastic-operator or determinantal-process identification is assumed here.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace OV.Ensembles

theorem huaPickrellRows_apply {β : ℝ} {hβ : 0 < β} {s : HPParameter}
    (D : HuaPickrellInput β hβ s) (N : ℕ) (A : Set (Tuple N)) (hA : MeasurableSet A) :
    (D.rows N : Measure (Tuple N)) A =
      (hpUnnormalized β s.value N univ)⁻¹ *
        ∫⁻ x in A, ENNReal.ofReal (hpWeight β s.value x) ∂chamberVolume N := by
  rw [CoherentDensityFamily.rows, normalize_apply]
  congr 1
  exact withDensity_apply _ hA

theorem inverseLaguerreRows_apply {β : ℝ} {hβ : 0 < β} {η : ILParameter}
    (D : InverseLaguerreInput β hβ η) (N : ℕ) (A : Set (Tuple N)) (hA : MeasurableSet A) :
    (D.rows N : Measure (Tuple N)) A =
      (ilUnnormalized β η.value N univ)⁻¹ *
        ∫⁻ x in A, ENNReal.ofReal (ilWeight β η.value x) ∂chamberVolume N := by
  rw [CoherentDensityFamily.rows, normalize_apply]
  congr 1
  exact withDensity_apply _ hA

/-- The stochastic Hua–Pickrell entire function: convergence of the literal
products at z/N and the distribution of the full O–V parameter, on one event
for every complex compact set. -/
theorem huaPickrell_convergence {β : ℝ} {hβ : 0 < β} {s : HPParameter}
    (D : HuaPickrellInput β hβ s)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num))) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      D.arrayLaw.map ω = D.boundaryLaw B ∧
      ∀ᵐ a ∂(D.arrayLaw : Measure InterlacingArray),
        Conditions a.normalizedRows (ω a) ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K := D.convergence (hβ := hβ) B

/-- Strict positivity is a consequence of the actual inverse-Laguerre density,
not a separate hypothesis on its coherent coupling. -/
theorem ilUnnormalized_ae_positive (β η : ℝ) (N : ℕ) :
    ∀ᵐ x ∂ilUnnormalized β η N, ∀ i, 0 < x.x i := by
  apply (ae_withDensity_iff (measurable_ilWeight β η N).ennreal_ofReal).2
  filter_upwards [] with x hx
  by_contra hn
  exact hx (by rw [ilWeight_eq_zero_of_not_pos β η x hn, ENNReal.ofReal_zero])

theorem inverseLaguerreRows_ae_positive {β : ℝ} {hβ : 0 < β} {η : ILParameter}
    (D : InverseLaguerreInput β hβ η) (N : ℕ) :
    ∀ᵐ x ∂(D.rows N : Measure (Tuple N)), ∀ i, 0 < x.x i :=
  Measure.ae_smul_measure (ilUnnormalized_ae_positive β η.value N) _

theorem inverseLaguerreArray_ae_positive {β : ℝ} {hβ : 0 < β} {η : ILParameter}
    (D : InverseLaguerreInput β hβ η) :
    ∀ᵐ a ∂(D.arrayLaw : Measure InterlacingArray), ∀ N i, 0 < (a.row N).x i := by
  apply ae_all_iff.mpr
  intro N
  have hp := inverseLaguerreRows_ae_positive D N
  rw [← D.rowLaw N] at hp
  exact (Measure.tendsto_ae_map (InterlacingArray.measurable_row N).aemeasurable).eventually hp

/-- Inverse-Laguerre convergence and all boundary restrictions that follow
from positivity alone. The residual linear exponential is retained: removing
it requires the separate trace identity of Ramirez–Rider, not merely AN. -/
theorem inverseLaguerre_convergence {β : ℝ} {hβ : 0 < β} {η : ILParameter}
    (D : InverseLaguerreInput β hβ η)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num))) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      D.arrayLaw.map ω = D.boundaryLaw B ∧
      ∀ᵐ a ∂(D.arrayLaw : Measure InterlacingArray),
        Conditions a.normalizedRows (ω a) ∧
        (ω a).neg = 0 ∧ Summable (ω a).pos ∧
        (∑' i, (ω a).pos i) ≤ (ω a).gamma1 ∧ (ω a).gamma2 = 0 ∧
        (∀ z : ℂ, E (ω a) z =
          Complex.exp (((-(ω a).gamma1 + ∑' i, (ω a).pos i : ℝ) : ℂ) * z) *
            (∏' i, (1 - z * ((ω a).pos i : ℂ)))) ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K := by
  obtain ⟨ω, hω, hlaw, hc⟩ := D.convergence (hβ := hβ) B
  refine ⟨ω, hω, hlaw, ?_⟩
  filter_upwards [hc, inverseLaguerreArray_ae_positive D] with a ha hpos
  have hp : ∀ N i, 0 ≤ (a.normalizedRows N).x i := by
    intro N i
    exact div_nonneg (hpos N i).le (Nat.cast_nonneg N)
  obtain ⟨hn, hs, ht, hγ, he⟩ := remark_2_7 ha.1 hp
  exact ⟨ha.1, hn, hs, ht, hγ, he, ha.2⟩

namespace CoherentDensityFamily

variable {raw : (N : ℕ) → Measure (Tuple N)}

/-- The invariant Hermitian lift at beta=2; its eigenvalue laws are the
specified normalized densities. Equality with a Lebesgue matrix-density
formula is a separate Weyl-integration statement. -/
noncomputable def matrixLaw (D : CoherentDensityFamily 1 zero_lt_one raw) :
    ProbabilityMeasure MatrixModel.InfiniteHermitian :=
  MatrixModel.matrixFromArray D.arrayLaw D.coherent

theorem matrixLaw_invariant (D : CoherentDensityFamily 1 zero_lt_one raw) :
    MatrixModel.UnitaryInfinityInvariant (D.matrixLaw : Measure MatrixModel.InfiniteHermitian) :=
  (MatrixModel.infiniteInvariant_iff_unitaryInfinityInvariant _).mp
    (MatrixModel.matrixFromArray_invariant D.arrayLaw D.coherent)

theorem matrixLaw_cornerArray (D : CoherentDensityFamily 1 zero_lt_one raw) :
    D.matrixLaw.map MatrixModel.cornerArray = D.arrayLaw :=
  MatrixModel.matrixFromArray_cornerArray D.arrayLaw D.coherent

theorem matrixLaw_spectralRows (D : CoherentDensityFamily 1 zero_lt_one raw) (N : ℕ) :
    MatrixModel.spectralRows D.matrixLaw N = D.rows N :=
  (MatrixModel.matrixFromArray_spectralRows D.arrayLaw D.coherent N).trans (D.rowLaw N)

theorem matrixLaw_corner (D : CoherentDensityFamily 1 zero_lt_one raw) (N : ℕ) :
    (D.matrixLaw : Measure MatrixModel.InfiniteHermitian).map (MatrixModel.corner N) =
      (MatrixModel.spectralMixture (D.rows N) : Measure (MatrixModel.Hermitian N)) := by
  change (MatrixModel.infiniteMatrixLaw _ : Measure MatrixModel.InfiniteHermitian).map _ = _
  rw [MatrixModel.infiniteMatrixLaw_corner]
  change (MatrixModel.spectralMixture (Orbital.rowLaw D.arrayLaw N) :
    Measure (MatrixModel.Hermitian N)) = _
  rw [D.rowLaw]

/-- Among literally U(infinity)-invariant probability laws, the prescribed
finite-dimensional eigenvalue densities determine this lift uniquely. -/
theorem matrixLaw_unique (D : CoherentDensityFamily 1 zero_lt_one raw)
    (M : ProbabilityMeasure MatrixModel.InfiniteHermitian)
    (hi : MatrixModel.UnitaryInfinityInvariant (M : Measure MatrixModel.InfiniteHermitian))
    (hr : ∀ N, MatrixModel.spectralRows M N = D.rows N) : M = D.matrixLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  apply MatrixModel.invariant_eq_of_corner_spectral_laws_eq _ _
    ((MatrixModel.infiniteInvariant_iff_unitaryInfinityInvariant _).mpr hi)
    ((MatrixModel.infiniteInvariant_iff_unitaryInfinityInvariant _).mpr D.matrixLaw_invariant)
  intro N
  rw [Measure.map_map (MatrixModel.measurable_eigenvalues N) (MatrixModel.measurable_corner N),
    Measure.map_map (MatrixModel.measurable_eigenvalues N) (MatrixModel.measurable_corner N)]
  exact congrArg (fun ν : ProbabilityMeasure (Tuple N) => (ν : Measure (Tuple N)))
    ((hr N).trans (D.matrixLaw_spectralRows N).symm)

/-- Section 3.2's characteristic-polynomial conclusion for the invariant
lift of a concrete beta=2 density family, with the matrix law constructed from that family. -/
theorem matrixLaw_convergence (D : CoherentDensityFamily 1 zero_lt_one raw)
    (B : Orbital.BoundaryTheorems 1 zero_lt_one) :
    ∃ ω : MatrixModel.InfiniteHermitian → Parameters, Measurable ω ∧
      D.matrixLaw.map ω = D.boundaryLaw B ∧
      ∀ᵐ A ∂(D.matrixLaw : Measure MatrixModel.InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun (N : ℕ) (z : ℂ) =>
            Matrix.det (1 - (z / (N : ℂ)) • (MatrixModel.corner N A).val))
          (E (ω A)) atTop K := by
  have hi : MatrixModel.InfiniteInvariant (D.matrixLaw : Measure MatrixModel.InfiniteHermitian) :=
    MatrixModel.matrixFromArray_invariant D.arrayLaw D.coherent
  obtain ⟨ω, hω, hlaw, hc⟩ := theorem_3_1_convergence B D.matrixLaw hi
  refine ⟨ω, hω, ?_, hc⟩
  apply hlaw.trans
  change B.lawEquiv.symm ⟨D.matrixLaw.map MatrixModel.cornerArray, _⟩ =
    B.lawEquiv.symm ⟨D.arrayLaw, D.coherent⟩
  exact congrArg B.lawEquiv.symm (Subtype.ext D.matrixLaw_cornerArray)

end CoherentDensityFamily
end OV.Ensembles
