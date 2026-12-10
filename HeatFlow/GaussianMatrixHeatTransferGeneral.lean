module

public import HeatFlow.GaussianMatrixHeatTransfer
public import HeatFlow.MatrixEntryTranslation

@[expose] public section
noncomputable section

open MeasureTheory MvPolynomial
open HeatFlow.MatrixCoordinateHeatAlgebra

namespace HeatFlow

/-- A determinant-type polynomial transfers from signed-coordinate heat to
spectral heat whenever its checked finite heat identity and frozen polynomial
representation are supplied. -/
private theorem aeval_coordinateHeatSum_eq_heat (N : Size)
    (p : MvPolynomial (CoordinateVariable N) ℂ)
    (f : EllipticCoordinateSpace N → Polynomial ℂ)
    (hpoly : ∀ y, coordinatePolynomial p y = f y)
    (hdegree : ∀ y, (f y).natDegree ≤ (N : ℕ))
    (hheat : ∀ cutoff a, coordinateHeatSum N cutoff a p = MatrixHeatAlgebra.spectralHeatSum cutoff (-a) p)
    (t : ℂ) (cutoff : ℕ) (hcutoff : (N : ℕ) / 2 + 1 ≤ cutoff)
    (y : EllipticCoordinateSpace N) (z : ℂ) :
    aeval (fun i : CoordinateVariable N => i.elim z y)
      (coordinateHeatSum N cutoff (-t / (2 * (N : ℕ) : ℂ)) p) =
      (heat N t (f y)).eval z := by
  rw [hheat]
  rw [heat_eq_sum_range N t _ cutoff
    ((Nat.add_le_add_right (Nat.div_le_div_right (hdegree y)) 1).trans hcutoff)]
  simp only [MatrixHeatAlgebra.spectralHeatSum, MatrixHeatAlgebra.spectralOperatorSum,
    map_sum, map_smul, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro k hk
  rw [aeval_spectralDerivative_pow, hpoly]
  simp only [neg_div, neg_neg, smul_eq_mul]

private theorem eval_productHeat_eq_heat (N : Size)
    (p : MvPolynomial (CoordinateVariable N) ℂ)
    (f : EllipticCoordinateSpace N → Polynomial ℂ)
    (hpoly : ∀ y, coordinatePolynomial p y = f y)
    (hdegree : ∀ y, (f y).natDegree ≤ (N : ℕ))
    (hheat : ∀ cutoff a, coordinateHeatSum N cutoff a p = MatrixHeatAlgebra.spectralHeatSum cutoff (-a) p)
    (c₀ c₁ : ℂ) (y : EllipticCoordinateSpace N) (z : ℂ) :
    eval y (ellipticProductHeat (ellipticCoordinatePseudo N c₁) (ellipticCoordinatePseudo N c₀)
      (specializeSpectral N z p)) = (heat N (c₀ - c₁) (f y)).eval z := by
  let q := specializeSpectral N z p
  let d := q.totalDegree
  let qp : coordinateDegreesLE (ι := EllipticCoordinateIndex N) d :=
    ⟨q, fun i => degreeOf_le_totalDegree q i⟩
  let difference := ellipticCoordinatePseudo N (c₁ - c₀)
  let coordinates : List (EllipticCoordinateIndex N) := Finset.univ.toList
  obtain ⟨m, hm⟩ := boundedProductCoordinateGenerator_isNilpotent d difference coordinates
  let cutoff := max m ((N : ℕ) / 2 + 1)
  have hc : boundedProductCoordinateGenerator d difference coordinates ^ cutoff = 0 :=
    pow_eq_zero_of_le (Nat.le_max_left _ _) hm
  have hs := productCoordinateHeat_eq_sum_generator d difference coordinates qp cutoff hc
  have hd : (fun i => ellipticCoordinatePseudo N c₁ i - ellipticCoordinatePseudo N c₀ i) = difference := by
    funext i
    exact ellipticCoordinatePseudo_sub N c₁ c₀ i
  have hp : ellipticProductHeat (ellipticCoordinatePseudo N c₁) (ellipticCoordinatePseudo N c₀) q =
      specializeSpectral N z (coordinateHeatSum N cutoff ((c₁ - c₀) / (2 * (N : ℕ))) p) := by
    rw [ellipticProductHeat, hd]
    exact hs.trans (sum_productCoordinateGenerator_specializeSpectral N z (c₁ - c₀) cutoff p)
  rw [hp, eval_specializeSpectral]
  have ha : (c₁ - c₀) / (2 * (N : ℕ) : ℂ) = -(c₀ - c₁) / (2 * (N : ℕ)) := by ring
  rw [ha]
  exact aeval_coordinateHeatSum_eq_heat N p f hpoly hdegree hheat (c₀ - c₁) cutoff
    (Nat.le_max_right _ _) y z

/-- An actual product-law norm transfer for determinant-type polynomials;
the finite polynomial heat identity is the only algebraic interface. -/
private theorem integral_coordinate_norm_transfer (N : Size) (S : ℝ)
    (p : MvPolynomial (CoordinateVariable N) ℂ)
    (f : EllipticCoordinateSpace N → Polynomial ℂ)
    (hpoly : ∀ y, coordinatePolynomial p y = f y)
    (hdegree : ∀ y, (f y).natDegree ≤ (N : ℕ))
    (hheat : ∀ cutoff a, coordinateHeatSum N cutoff a p = MatrixHeatAlgebra.spectralHeatSum cutoff (-a) p)
    (c₀ c₁ : ℂ) (h₀ : ‖c₀‖ ≤ S) (h₁ : ‖c₁‖ ≤ S) (z : ℂ) :
    (∫ y, ‖(heat N (c₀ - c₁) (f y)).eval z‖ ^ 2 ∂ellipticCoordinateLaw N S c₀) =
      ∫ y, ‖(f y).eval z‖ ^ 2 ∂ellipticCoordinateLaw N S c₁ := by
  let σ : EllipticCoordinateIndex N → ℝ := fun _ => S / (N : ℕ)
  have hb₀ (i : EllipticCoordinateIndex N) : ‖ellipticCoordinatePseudo N c₀ i‖ ≤ σ i :=
    ellipticCoordinatePseudo_admissible N S c₀ h₀ i
  have hb₁ (i : EllipticCoordinateIndex N) : ‖ellipticCoordinatePseudo N c₁ i‖ ≤ σ i :=
    ellipticCoordinatePseudo_admissible N S c₁ h₁ i
  have h := integral_ellipticProductGaussian_heat_norm_sq σ
    (ellipticCoordinatePseudo N c₁) (ellipticCoordinatePseudo N c₀) hb₁ hb₀
    (specializeSpectral N z p)
  change (∫ y, ‖eval y (ellipticProductHeat (ellipticCoordinatePseudo N c₁)
      (ellipticCoordinatePseudo N c₀) (specializeSpectral N z p))‖ ^ 2
      ∂ellipticCoordinateLaw N S c₀) =
    (∫ y, ‖eval y (specializeSpectral N z p)‖ ^ 2 ∂ellipticCoordinateLaw N S c₁) at h
  simp only [eval_productHeat_eq_heat N p f hpoly hdegree hheat c₀ c₁,
    eval_specializeSpectral, MvPolynomial.aeval_eq_eval, eval_eq_coordinatePolynomial_eval, hpoly] at h
  exact h

/-- Deterministic entry translation preserves the literal characteristic-polynomial representation. -/
theorem coordinatePolynomial_translatedCoordinateCharacteristic (N : Size) (A : Mat N)
    (y : EllipticCoordinateSpace N) :
    coordinatePolynomial (translatedCoordinateCharacteristic N A) y =
      (A + ellipticCoordinateReassembly N y).charpoly := by
  apply Polynomial.funext
  intro z
  rw [← eval_eq_coordinatePolynomial_eval]
  exact aeval_translatedCoordinateCharacteristic N A z y

/-- Full finite matrix-coordinate covariance norm transfer, including every
admissible complex covariance endpoint and arbitrary deterministic complex shift. -/
theorem integral_ellipticCoordinate_covarianceHeat_charpoly_norm_sq
    (N : Size) (S : ℝ) (c₀ c₁ : ℂ) (h₀ : ‖c₀‖ ≤ S) (h₁ : ‖c₁‖ ≤ S)
    (A : Mat N) (z : ℂ) :
    (∫ y, ‖(covarianceHeat N c₀ c₁ (A + ellipticCoordinateReassembly N y).charpoly).eval z‖ ^ 2
      ∂ellipticCoordinateLaw N S c₀) =
      ∫ y, ‖(A + ellipticCoordinateReassembly N y).charpoly.eval z‖ ^ 2
        ∂ellipticCoordinateLaw N S c₁ := by
  exact integral_coordinate_norm_transfer N S (translatedCoordinateCharacteristic N A)
    (fun y => (A + ellipticCoordinateReassembly N y).charpoly)
    (coordinatePolynomial_translatedCoordinateCharacteristic N A)
    (fun y => by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact le_rfl)
    (coordinateHeatSum_translatedCharacteristic N A) c₀ c₁ h₀ h₁ z

/-- Proposition 2.2 / the finite matrix second-moment deformation: two actual
elliptic Gaussian matrix laws of common variance have exactly the
covariance-heat transferred shifted characteristic-polynomial norm. The sample
spaces and their coupling are arbitrary; admissibility follows from the laws. -/
theorem EllipticGaussian.integral_covarianceHeat_charpoly_norm_sq_eq
    {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {P₀ : Measure Ω₀} {P₁ : Measure Ω₁} {N : Size} {S : ℝ} {c₀ c₁ : ℂ}
    {X₀ : Ω₀ → Mat N} {X₁ : Ω₁ → Mat N}
    (hX₀ : EllipticGaussian P₀ N S c₀ X₀) (hX₁ : EllipticGaussian P₁ N S c₁ X₁)
    (A : Mat N) (z : ℂ) :
    (∫ ω, ‖(covarianceHeat N c₀ c₁ (A + X₀ ω).charpoly).eval z‖ ^ 2 ∂P₀) =
      ∫ ω, ‖(A + X₁ ω).charpoly.eval z‖ ^ 2 ∂P₁ := by
  have hm : Measurable (fun M : Mat N => A + M) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_const.add Matrix.measurable_apply
  have hL := hX₀.integral_eq_coordinate
    (fun M : Mat N => ‖(heat N (c₀ - c₁) (A + M).charpoly).eval z‖ ^ 2)
    ((measurable_heat_charpoly_norm_sq N (c₀ - c₁) z).comp hm)
  have hmR : Measurable (fun M : Mat N => ‖(A + M).charpoly.eval z‖ ^ 2) := by
    simpa only [heat_zero_time, Function.comp_def] using (measurable_heat_charpoly_norm_sq N 0 z).comp hm
  have hR := hX₁.integral_eq_coordinate
    (fun M : Mat N => ‖(A + M).charpoly.eval z‖ ^ 2) hmR
  change (∫ ω, ‖(heat N (c₀ - c₁) (A + X₀ ω).charpoly).eval z‖ ^ 2 ∂P₀) = _
  rw [hL, hR]
  exact integral_ellipticCoordinate_covarianceHeat_charpoly_norm_sq N S c₀ c₁
    hX₀.norm_covariance_le hX₁.norm_covariance_le A z

end HeatFlow
