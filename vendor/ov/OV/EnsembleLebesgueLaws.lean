module

public import OV.WeylWeightedLaws

/-! # Actual Hua–Pickrell and inverse-Laguerre matrix densities

The reference measure is the independent real-diagonal / planar-complex-upper
Lebesgue measure. Both parameter ranges and the exp(-2/x) convention are kept.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OV.Ensembles

open OV.MatrixModel

noncomputable def hpMatrixBody (s : ℂ) (N : ℕ) (x : Tuple N) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, hpOneBody 2 s N (x.x i))

noncomputable def ilMatrixBody (η : ℝ) (N : ℕ) (x : Tuple N) : ℝ≥0∞ :=
  if ∀ i, 0 < x.x i then
    ENNReal.ofReal (∏ i, (x.x i) ^ (-η - 2 * (N : ℝ)) * Real.exp (-2 / x.x i))
  else 0

theorem measurable_hpMatrixBody (s : ℂ) (N : ℕ) : Measurable (hpMatrixBody s N) :=
  (Finset.measurable_prod _ (fun i _ => (measurable_hpOneBody 2 s N).comp
    (Tuple.measurable_entry i))).ennreal_ofReal

theorem measurable_ilMatrixBody (η : ℝ) (N : ℕ) : Measurable (ilMatrixBody η N) := by
  unfold ilMatrixBody
  apply Measurable.ite
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (Tuple.measurable_entry i))
  · apply Measurable.ennreal_ofReal
    apply Finset.measurable_prod
    intro i _
    have hi := Tuple.measurable_entry i
    fun_prop
  · exact measurable_const

theorem weightedChamberMeasure_hpMatrixBody (s : ℂ) (N : ℕ) :
    weightedChamberMeasure (hpMatrixBody s N) = hpUnnormalized 2 s N := by
  unfold weightedChamberMeasure hpUnnormalized
  congr 1
  funext x
  rw [hpWeight, ENNReal.ofReal_mul (Finset.prod_nonneg
    (fun i _ => (hpOneBody_pos 2 s N (x.x i)).le))]
  exact mul_comm _ _

theorem weightedChamberMeasure_ilMatrixBody (η : ℝ) (N : ℕ) :
    weightedChamberMeasure (ilMatrixBody η N) = ilUnnormalized 2 η N := by
  unfold weightedChamberMeasure ilUnnormalized
  congr 1
  funext x
  rw [ilWeight, ilMatrixBody]
  by_cases hx : ∀ i, 0 < x.x i
  · rw [ite_eq_left hx, ite_eq_left hx]
    simp_rw [ilExponent_two]
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ =>
      mul_nonneg (Real.rpow_nonneg (hx i).le _) (Real.exp_pos _).le))]
    exact mul_comm _ _
  · rw [ite_eq_right hx, ite_eq_right hx, ENNReal.ofReal_zero, mul_zero]

theorem hpMatrixBody_mass (s : HPParameter) (N : ℕ) :
    FinitePositiveMass (weightedChamberMeasure (hpMatrixBody s.value N)) := by
  rw [weightedChamberMeasure_hpMatrixBody]
  exact (canonicalHuaPickrellMatrixInput s).mass N

theorem ilMatrixBody_mass (η : ILParameter) (N : ℕ) :
    FinitePositiveMass (weightedChamberMeasure (ilMatrixBody η.value N)) := by
  rw [weightedChamberMeasure_ilMatrixBody]
  exact (canonicalInverseLaguerreMatrixInput η).mass N

noncomputable def huaPickrellLebesgueLaw (s : HPParameter) (N : ℕ) : ProbabilityMeasure (Hermitian N) :=
  normalize (weightedHermitianMeasure (hpMatrixBody s.value N))
    (weightedHermitianMeasure_finitePositiveMass _ (measurable_hpMatrixBody s.value N) (hpMatrixBody_mass s N))

noncomputable def inverseLaguerreLebesgueLaw (η : ILParameter) (N : ℕ) : ProbabilityMeasure (Hermitian N) :=
  normalize (weightedHermitianMeasure (ilMatrixBody η.value N))
    (weightedHermitianMeasure_finitePositiveMass _ (measurable_ilMatrixBody η.value N) (ilMatrixBody_mass η N))

/-- Identification with the canonical invariant lift uses only the proved
Weyl formula and finite-dimensional invariant uniqueness, with no AN input. -/
theorem canonicalHuaPickrellMatrixLaw_corner_density (s : HPParameter) (N : ℕ) :
    (canonicalHuaPickrellMatrixLaw s : Measure InfiniteHermitian).map (corner N) =
      (huaPickrellLebesgueLaw s N : Measure (Hermitian N)) := by
  rw [show (canonicalHuaPickrellMatrixLaw s : Measure InfiniteHermitian) =
    ((canonicalHuaPickrellMatrixInput s).matrixLaw : Measure InfiniteHermitian) from rfl,
    CoherentDensityFamily.matrixLaw_corner]
  apply invariant_eq_of_spectral_law_eq
  · exact spectral_mixture_invariant _
  · exact normalized_weightedHermitianMeasure_invariant _ (measurable_hpMatrixBody s.value N) (hpMatrixBody_mass s N)
  · change (matrixOrbitalKernel N ∘ₘ ((canonicalHuaPickrellMatrixInput s).rows N : Measure (Tuple N))).map eigenvalues = _
    rw [spectral_mixture_spectrum]
    symm
    unfold huaPickrellLebesgueLaw
    rw [normalized_weightedHermitianMeasure_map _ (measurable_hpMatrixBody s.value N) (hpMatrixBody_mass s N)]
    unfold CoherentDensityFamily.rows
    congr 2
    exact weightedChamberMeasure_hpMatrixBody s.value N

theorem canonicalInverseLaguerreMatrixLaw_corner_density (η : ILParameter) (N : ℕ) :
    (canonicalInverseLaguerreMatrixLaw η : Measure InfiniteHermitian).map (corner N) =
      (inverseLaguerreLebesgueLaw η N : Measure (Hermitian N)) := by
  rw [show (canonicalInverseLaguerreMatrixLaw η : Measure InfiniteHermitian) =
    ((canonicalInverseLaguerreMatrixInput η).matrixLaw : Measure InfiniteHermitian) from rfl,
    CoherentDensityFamily.matrixLaw_corner]
  apply invariant_eq_of_spectral_law_eq
  · exact spectral_mixture_invariant _
  · exact normalized_weightedHermitianMeasure_invariant _ (measurable_ilMatrixBody η.value N) (ilMatrixBody_mass η N)
  · change (matrixOrbitalKernel N ∘ₘ ((canonicalInverseLaguerreMatrixInput η).rows N : Measure (Tuple N))).map eigenvalues = _
    rw [spectral_mixture_spectrum]
    symm
    unfold inverseLaguerreLebesgueLaw
    rw [normalized_weightedHermitianMeasure_map _ (measurable_ilMatrixBody η.value N) (ilMatrixBody_mass η N)]
    unfold CoherentDensityFamily.rows
    congr 2
    exact weightedChamberMeasure_ilMatrixBody η.value N

end OV.Ensembles
