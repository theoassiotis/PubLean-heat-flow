module

public import HeatFlow.GaussianProductHeatOperator
public import HeatFlow.MatrixSpectralSpecialization
public import HeatFlow.GinibreHeatMomentTransport

@[expose] public section
noncomputable section

open MeasureTheory MvPolynomial
open HeatFlow.MatrixCoordinateHeatAlgebra

namespace HeatFlow

/-- The characteristic polynomial pulled back to the independent matrix coordinates. -/
def formalCoordinateCharpoly (N : Size) : MvPolynomial (CoordinateVariable N) ℂ :=
  coordinatePullback N (MatrixHeatAlgebra.characteristic (R := ℂ) (Fin (N : ℕ)))

/-- Freezing the matrix coordinates gives exactly the literal matrix characteristic polynomial. -/
theorem coordinatePolynomial_formalCoordinateCharpoly (N : Size) (y : EllipticCoordinateSpace N) :
    coordinatePolynomial (formalCoordinateCharpoly N) y =
      (ellipticCoordinateReassembly N y).charpoly := by
  apply Polynomial.funext
  intro z
  rw [← eval_eq_coordinatePolynomial_eval]
  exact aeval_coordinatePullback_characteristic N z y

/-- Evaluated formal spectral derivatives are ordinary derivatives of the frozen polynomial. -/
theorem aeval_spectralDerivative_pow (N : Size) (p : MvPolynomial (CoordinateVariable N) ℂ)
    (k : ℕ) (y : EllipticCoordinateSpace N) (z : ℂ) :
    aeval (fun i => i.elim z y) ((MatrixHeatAlgebra.spectralDerivative ^ k) p) =
      (Polynomial.derivative^[k] (coordinatePolynomial p y)).eval z := by
  rw [pow_apply_eq_iterate]
  change eval (fun i => i.elim z y) ((pderiv none)^[k] p) = _
  rw [eval_eq_coordinatePolynomial_eval]
  congr 1
  simp only [coordinatePolynomial, optionEquivLeft_iterate_pderiv_none,
    Polynomial.iterate_derivative_map]

/-- The finite coordinate contraction exponential evaluates to the scalar
heat-characteristic polynomial, with the exact sign and an explicit sufficient cutoff. -/
theorem aeval_coordinateHeatSum_formalCoordinateCharpoly (N : Size) (t : ℂ)
    (cutoff : ℕ) (hcutoff : (N : ℕ) / 2 + 1 ≤ cutoff)
    (y : EllipticCoordinateSpace N) (z : ℂ) :
    aeval (fun i : CoordinateVariable N => i.elim z y)
      (coordinateHeatSum N cutoff (-t / (2 * (N : ℕ) : ℂ)) (formalCoordinateCharpoly N)) =
      (heat N t (ellipticCoordinateReassembly N y).charpoly).eval z := by
  rw [formalCoordinateCharpoly, coordinateHeatSum_characteristic]
  rw [heat_eq_sum_range N t _ cutoff (by
    simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using hcutoff)]
  simp only [MatrixHeatAlgebra.spectralHeatSum, MatrixHeatAlgebra.spectralOperatorSum,
    map_sum, map_smul, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro k hk
  rw [aeval_spectralDerivative_pow, ← coordinatePolynomial_formalCoordinateCharpoly]
  simp only [formalCoordinateCharpoly, neg_div, neg_neg, smul_eq_mul]

/-- The simultaneous boundary-to-circular coordinate heat is precisely the
negative-time spectral heat of the actual reassembled characteristic polynomial. -/
theorem eval_ellipticProductHeat_formalCoordinateCharpoly (N : Size)
    (y : EllipticCoordinateSpace N) (z : ℂ) :
    eval y (ellipticProductHeat (ellipticCoordinatePseudo N 1) (fun _ => 0)
      (specializeSpectral N z (formalCoordinateCharpoly N))) =
      (heat N (-1) (ellipticCoordinateReassembly N y).charpoly).eval z := by
  let q := specializeSpectral N z (formalCoordinateCharpoly N)
  let d := q.totalDegree
  let p : coordinateDegreesLE (ι := EllipticCoordinateIndex N) d :=
    ⟨q, fun i => degreeOf_le_totalDegree q i⟩
  let difference := ellipticCoordinatePseudo N 1
  let coordinates : List (EllipticCoordinateIndex N) := Finset.univ.toList
  obtain ⟨m, hm⟩ := boundedProductCoordinateGenerator_isNilpotent d difference coordinates
  let cutoff := max m ((N : ℕ) / 2 + 1)
  have hc : boundedProductCoordinateGenerator d difference coordinates ^ cutoff = 0 :=
    pow_eq_zero_of_le (Nat.le_max_left _ _) hm
  have hs := productCoordinateHeat_eq_sum_generator d difference coordinates p cutoff hc
  have hp : ellipticProductHeat (ellipticCoordinatePseudo N 1) (fun _ => 0) q =
      specializeSpectral N z (coordinateHeatSum N cutoff (1 / (2 * (N : ℕ)))
        (formalCoordinateCharpoly N)) := by
    simpa only [ellipticProductHeat, sub_zero] using hs.trans
      (sum_productCoordinateGenerator_specializeSpectral N z 1 cutoff (formalCoordinateCharpoly N))
  rw [hp, eval_specializeSpectral]
  simpa only [neg_neg] using
    aeval_coordinateHeatSum_formalCoordinateCharpoly N (-1) cutoff (Nat.le_max_right _ _) y z

/-- The exact coordinate-model heat second moment identity from circular Ginibre
to the real covariance boundary. All algebraic and analytic inputs are discharged. -/
theorem coordinateCharpolySecondMoment_ginibre_heat (N : Size) (z : ℂ) :
    coordinateCharpolySecondMoment N 0 (-1) z = coordinateCharpolySecondMoment N 1 0 z := by
  let σ : EllipticCoordinateIndex N → ℝ := fun _ => 1 / (N : ℕ)
  let κ := ellipticCoordinatePseudo N 1
  let q := specializeSpectral N z (formalCoordinateCharpoly N)
  have h₀ : ∀ i, ‖κ i‖ ≤ σ i := by
    intro i
    exact ellipticCoordinatePseudo_admissible N 1 1 (by norm_num) i
  have h₁ : ∀ i : EllipticCoordinateIndex N, ‖(0 : ℂ)‖ ≤ σ i := by
    intro i
    dsimp [σ]
    simp only [norm_zero]
    positivity
  have h := integral_ellipticProductGaussian_heat_norm_sq σ κ (fun _ => 0) h₀ h₁ q
  have hz : ellipticProductGaussian σ (fun _ : EllipticCoordinateIndex N => (0 : ℂ)) =
      ellipticCoordinateLaw N 1 0 := by
    unfold ellipticCoordinateLaw
    congr 1
    funext i
    simp [ellipticCoordinatePseudo]
  have ho : ellipticProductGaussian σ κ = ellipticCoordinateLaw N 1 1 := rfl
  rw [hz, ho] at h
  dsimp only [κ, q] at h
  simp only [eval_ellipticProductHeat_formalCoordinateCharpoly] at h
  simp only [eval_specializeSpectral, formalCoordinateCharpoly, aeval_coordinatePullback_characteristic] at h
  simpa only [coordinateCharpolySecondMoment, heat_zero_time] using h

/-- Ginibre-to-GUE finite heat second-moment transfer, with every mathematical
input supplied by the checked scalar/product Gaussian and determinant identities. -/
theorem ginibreHeatSecondMomentTransfer {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : RandomMatrixSequence Ω) :
    Conditional.GinibreHeatSecondMomentTransfer P G :=
  Conditional.ginibreHeatSecondMomentTransfer_of_coordinate_identity P G
    coordinateCharpolySecondMoment_ginibre_heat

end HeatFlow
