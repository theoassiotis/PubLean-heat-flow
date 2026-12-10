module

public import OV.EnsembleBoundary
public import OV.HuaPickrellPowers

/-! # The beta=2 specializations for Section 3.2

The invariant lifts are characterized by their exact Hua–Pickrell or
inverse-Laguerre eigenvalue densities. Identifying them with the source's
Lebesgue matrix-density formulas requires the separate Weyl integration formula.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace OV.Ensembles

abbrev HuaPickrellMatrixInput (s : HPParameter) :=
  CoherentDensityFamily 1 zero_lt_one (hpUnnormalized 2 s.value)

abbrev InverseLaguerreMatrixInput (η : ILParameter) :=
  CoherentDensityFamily 1 zero_lt_one (ilUnnormalized 2 η.value)

/-- No change of the density, admissible parameter, or finite-dimensional
input occurs at beta=2: theta=1 exactly. -/
theorem huaPickrell_betaTwo_input (s : HPParameter) :
    HuaPickrellInput 2 (by norm_num) s = HuaPickrellMatrixInput s := by
  unfold HuaPickrellInput HuaPickrellMatrixInput
  norm_num

theorem inverseLaguerre_betaTwo_input (η : ILParameter) :
    InverseLaguerreInput 2 (by norm_num) η = InverseLaguerreMatrixInput η := by
  unfold InverseLaguerreInput InverseLaguerreMatrixInput
  norm_num

/-- Section 3.2: a.s. locally uniform convergence of the determinant polynomials
of the Hua–Pickrell invariant lift, with its full boundary law. -/
theorem huaPickrell_matrix_convergence {s : HPParameter}
    (D : HuaPickrellMatrixInput s) (B : Orbital.BoundaryTheorems 1 zero_lt_one) :
    ∃ ω : MatrixModel.InfiniteHermitian → Parameters, Measurable ω ∧
      D.matrixLaw.map ω = D.boundaryLaw B ∧
      ∀ᵐ A ∂(D.matrixLaw : Measure MatrixModel.InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun (N : ℕ) (z : ℂ) =>
            Matrix.det (1 - (z / (N : ℂ)) • (MatrixModel.corner N A).val))
          (E (ω A)) atTop K := D.matrixLaw_convergence B

/-- Section 3.2: the corresponding determinant limit for inverse-Laguerre. -/
theorem inverseLaguerre_matrix_convergence {η : ILParameter}
    (D : InverseLaguerreMatrixInput η) (B : Orbital.BoundaryTheorems 1 zero_lt_one) :
    ∃ ω : MatrixModel.InfiniteHermitian → Parameters, Measurable ω ∧
      D.matrixLaw.map ω = D.boundaryLaw B ∧
      ∀ᵐ A ∂(D.matrixLaw : Measure MatrixModel.InfiniteHermitian), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun (N : ℕ) (z : ℂ) =>
            Matrix.det (1 - (z / (N : ℂ)) • (MatrixModel.corner N A).val))
          (E (ω A)) atTop K := D.matrixLaw_convergence B

/-- The same nu_IL support restrictions for the beta=2 invariant matrix lift. -/
theorem inverseLaguerre_matrix_boundary_support {η : ILParameter}
    (D : InverseLaguerreMatrixInput η) (B : Orbital.BoundaryTheorems 1 zero_lt_one) :
    ∀ᵐ ω ∂(D.boundaryLaw B : Measure Parameters), PositiveBoundary ω := by
  apply D.boundary_positive_of_rows B
  intro N
  have hp : ∀ᵐ x ∂(D.rows N : Measure (Tuple N)), ∀ i, 0 < x.x i :=
    Measure.ae_smul_measure (ilUnnormalized_ae_positive 2 η.value N) _
  filter_upwards [hp] with x hx i
  exact (hx i).le

end OV.Ensembles
