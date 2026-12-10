module

public import HeatFlow.GaussianProductPolynomialMoments
public import HeatFlow.GaussianEllipticBoundary
public import HeatFlow.EllipticGaussianModel
public import HeatFlow.Ginibre

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Polynomial

namespace HeatFlow

abbrev EllipticCoordinateIndex (N : Size) := Fin (N : ℕ) × Fin (N : ℕ)
abbrev EllipticCoordinateSpace (N : Size) := EllipticCoordinateIndex N → ℂ

/-- The diagonalized pseudocovariance is positive above the diagonal and negative below it. -/
def ellipticCoordinatePseudo (N : Size) (c : ℂ) (ij : EllipticCoordinateIndex N) : ℂ :=
  (if ij.1 ≤ ij.2 then c else -c) / (N : ℕ)

/-- Independent scalar elliptic coordinates for the finite matrix model. -/
def ellipticCoordinateLaw (N : Size) (v : ℝ) (c : ℂ) : Measure (EllipticCoordinateSpace N) :=
  ellipticProductGaussian (fun _ => v / (N : ℕ)) (ellipticCoordinatePseudo N c)

instance ellipticCoordinateLaw_probability (N : Size) (v : ℝ) (c : ℂ) :
    IsProbabilityMeasure (ellipticCoordinateLaw N v c) := by
  unfold ellipticCoordinateLaw
  infer_instance

/-- The fixed coefficient in the two-coordinate orthogonal change of variables. -/
def ellipticCoordinateScale : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- Coefficient of the coordinate in its original ordered position. -/
def ellipticCoordinateAlpha (N : Size) (i j : Fin (N : ℕ)) : ℂ :=
  if i = j then 1 else if i < j then ellipticCoordinateScale else -ellipticCoordinateScale

/-- Coefficient of the transposed coordinate. -/
def ellipticCoordinateBeta (N : Size) (i j : Fin (N : ℕ)) : ℂ :=
  if i = j then 0 else ellipticCoordinateScale

/-- The explicit linear reassembly of independent scalar coordinates into a matrix. -/
def ellipticCoordinateReassembly (N : Size) : EllipticCoordinateSpace N →L[ℝ] Mat N where
  toFun y i j := ellipticCoordinateAlpha N i j * y (i, j) +
    ellipticCoordinateBeta N i j * y (j, i)
  map_add' y z := by
    ext i j
    change ellipticCoordinateAlpha N i j * (y (i, j) + z (i, j)) +
      ellipticCoordinateBeta N i j * (y (j, i) + z (j, i)) =
      (ellipticCoordinateAlpha N i j * y (i, j) + ellipticCoordinateBeta N i j * y (j, i)) +
      (ellipticCoordinateAlpha N i j * z (i, j) + ellipticCoordinateBeta N i j * z (j, i))
    ring
  map_smul' a y := by
    ext i j
    change ellipticCoordinateAlpha N i j * (a • y (i, j)) +
      ellipticCoordinateBeta N i j * (a • y (j, i)) =
      a • (ellipticCoordinateAlpha N i j * y (i, j) + ellipticCoordinateBeta N i j * y (j, i))
    simp only [Complex.real_smul]
    ring
  cont := continuous_matrix fun i j => by fun_prop

@[simp]
theorem ellipticCoordinateReassembly_apply (N : Size) (y : EllipticCoordinateSpace N)
    (i j : Fin (N : ℕ)) :
    ellipticCoordinateReassembly N y i j =
      ellipticCoordinateAlpha N i j * y (i, j) + ellipticCoordinateBeta N i j * y (j, i) := rfl

@[simp]
theorem ellipticCoordinateReassembly_diag (N : Size) (y : EllipticCoordinateSpace N)
    (i : Fin (N : ℕ)) : ellipticCoordinateReassembly N y i i = y (i, i) := by
  simp [ellipticCoordinateReassembly_apply, ellipticCoordinateAlpha, ellipticCoordinateBeta]

theorem ellipticCoordinateReassembly_upper (N : Size) (y : EllipticCoordinateSpace N)
    (i j : Fin (N : ℕ)) (hij : i < j) :
    ellipticCoordinateReassembly N y i j = (y (i, j) + y (j, i)) / (Real.sqrt 2 : ℂ) := by
  simp only [ellipticCoordinateReassembly_apply, ellipticCoordinateAlpha, ellipticCoordinateBeta,
    ne_of_lt hij, ↓reduceIte, hij, ellipticCoordinateScale, div_eq_mul_inv]
  ring

theorem ellipticCoordinateReassembly_lower (N : Size) (y : EllipticCoordinateSpace N)
    (i j : Fin (N : ℕ)) (hji : j < i) :
    ellipticCoordinateReassembly N y i j = (y (j, i) - y (i, j)) / (Real.sqrt 2 : ℂ) := by
  simp only [ellipticCoordinateReassembly_apply, ellipticCoordinateAlpha, ellipticCoordinateBeta,
    ne_of_gt hji, ↓reduceIte, not_lt_of_gt hji, ellipticCoordinateScale, div_eq_mul_inv]
  ring

theorem ellipticCoordinateScale_sq : ellipticCoordinateScale ^ 2 = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by exact_mod_cast hs
  simp only [ellipticCoordinateScale, inv_pow, hc]
  norm_num

@[simp]
theorem star_ellipticCoordinateScale : star ellipticCoordinateScale = ellipticCoordinateScale := by
  simp [ellipticCoordinateScale]

@[simp]
theorem star_ellipticCoordinateAlpha (N : Size) (i j : Fin (N : ℕ)) :
    star (ellipticCoordinateAlpha N i j) = ellipticCoordinateAlpha N i j := by
  unfold ellipticCoordinateAlpha
  split_ifs <;> simp

@[simp]
theorem star_ellipticCoordinateBeta (N : Size) (i j : Fin (N : ℕ)) :
    star (ellipticCoordinateBeta N i j) = ellipticCoordinateBeta N i j := by
  unfold ellipticCoordinateBeta
  split_ifs <;> simp

/-- Closed covariance admissibility holds for each independent source coordinate. -/
theorem ellipticCoordinatePseudo_admissible (N : Size) (v : ℝ) (c : ℂ)
    (h : ‖c‖ ≤ v) (ij : EllipticCoordinateIndex N) :
    ‖ellipticCoordinatePseudo N c ij‖ ≤ v / (N : ℕ) := by
  unfold ellipticCoordinatePseudo
  split_ifs
  · exact ellipticScalar_admissible_div_size_closed N v c h
  · exact ellipticScalar_admissible_div_size_closed N v (-c) (by simpa using h)

@[simp]
theorem ellipticCoordinateLaw_map_eval (N : Size) (v : ℝ) (c : ℂ)
    (ij : EllipticCoordinateIndex N) :
    (ellipticCoordinateLaw N v c).map (fun y => y ij) =
      ellipticScalarGaussian (v / (N : ℕ)) (ellipticCoordinatePseudo N c ij) :=
  (measurePreserving_eval (fun ij =>
    ellipticScalarGaussian (v / (N : ℕ)) (ellipticCoordinatePseudo N c ij)) ij).map_eq

/-- The independent coordinate array is jointly real Gaussian. -/
theorem ellipticCoordinateLaw_hasGaussianLaw (N : Size) (v : ℝ) (c : ℂ) :
    HasGaussianLaw (id : EllipticCoordinateSpace N → EllipticCoordinateSpace N)
      (ellipticCoordinateLaw N v c) := by
  have hg (ij : EllipticCoordinateIndex N) :
      HasGaussianLaw (fun y : EllipticCoordinateSpace N => y ij) (ellipticCoordinateLaw N v c) := by
    refine ⟨(measurable_pi_apply ij).aemeasurable, ?_⟩
    rw [ellipticCoordinateLaw_map_eval]
    infer_instance
  exact iIndepFun.hasGaussianLaw hg (iIndepFun_pi (fun _ => measurable_id.aemeasurable))

/-- The reassembled matrix is jointly real Gaussian, without selecting any global matrix norm. -/
theorem ellipticCoordinateReassembly_isGaussian (N : Size) (v : ℝ) (c : ℂ) :
    IsGaussian ((ellipticCoordinateLaw N v c).map (ellipticCoordinateReassembly N)) :=
  (HasGaussianLaw.map_of_measurable (ellipticCoordinateReassembly N)
    (ellipticCoordinateLaw_hasGaussianLaw N v c)
    (ellipticCoordinateReassembly N).continuous.measurable).isGaussian_map

private theorem scalar_closed_mean (σ : ℝ) (κ : ℂ) (h : ‖κ‖ ≤ σ) :
    (∫ z : ℂ, z ∂ellipticScalarGaussian σ κ) = 0 := by
  simpa using ellipticScalarGaussian_polynomial_stein_closed σ κ h 1 1

private theorem scalar_closed_mul_star (σ : ℝ) (κ : ℂ) (h : ‖κ‖ ≤ σ) :
    (∫ z : ℂ, z * star z ∂ellipticScalarGaussian σ κ) = (σ : ℂ) := by
  simpa using ellipticScalarGaussian_polynomial_stein_closed σ κ h 1 X

private theorem scalar_closed_mul (σ : ℝ) (κ : ℂ) (h : ‖κ‖ ≤ σ) :
    (∫ z : ℂ, z * z ∂ellipticScalarGaussian σ κ) = κ := by
  simpa using ellipticScalarGaussian_polynomial_stein_closed σ κ h X 1

private theorem integral_coordinate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Size) (v : ℝ) (c : ℂ) (ij : EllipticCoordinateIndex N) (f : ℂ → E)
    (hf : AEStronglyMeasurable f
      (ellipticScalarGaussian (v / (N : ℕ)) (ellipticCoordinatePseudo N c ij))) :
    (∫ y, f (y ij) ∂ellipticCoordinateLaw N v c) =
      ∫ z, f z ∂ellipticScalarGaussian (v / (N : ℕ)) (ellipticCoordinatePseudo N c ij) := by
  have hm := ellipticCoordinateLaw_map_eval N v c ij
  have hf' : AEStronglyMeasurable f ((ellipticCoordinateLaw N v c).map (fun y => y ij)) := by
    rw [hm]
    exact hf
  rw [← integral_map (measurable_pi_apply ij).aemeasurable hf', hm]

/-- Every independent coordinate has the required zero mean. -/
theorem integral_ellipticCoordinate (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ ≤ v)
    (ij : EllipticCoordinateIndex N) :
    (∫ y, y ij ∂ellipticCoordinateLaw N v c) = 0 := by
  rw [integral_coordinate N v c ij (fun z : ℂ => z) continuous_id.aestronglyMeasurable]
  exact scalar_closed_mean _ _ (ellipticCoordinatePseudo_admissible N v c h ij)

/-- The diagonal conjugated moment of an independent coordinate. -/
theorem integral_ellipticCoordinate_mul_star_self (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ ≤ v)
    (ij : EllipticCoordinateIndex N) :
    (∫ y, y ij * star (y ij) ∂ellipticCoordinateLaw N v c) = (v : ℂ) / (N : ℕ) := by
  rw [integral_coordinate N v c ij (fun z => z * star z) (by fun_prop)]
  rw [scalar_closed_mul_star _ _ (ellipticCoordinatePseudo_admissible N v c h ij)]
  simp

/-- The diagonal unconjugated moment remembers the coordinate's sign. -/
theorem integral_ellipticCoordinate_mul_self (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ ≤ v)
    (ij : EllipticCoordinateIndex N) :
    (∫ y, y ij * y ij ∂ellipticCoordinateLaw N v c) = ellipticCoordinatePseudo N c ij := by
  rw [integral_coordinate N v c ij (fun z => z * z) (by fun_prop)]
  exact scalar_closed_mul _ _ (ellipticCoordinatePseudo_admissible N v c h ij)

/-- The scalar coordinate projections are mutually independent. -/
theorem ellipticCoordinateLaw_independent (N : Size) (v : ℝ) (c : ℂ) :
    iIndepFun (fun ij : EllipticCoordinateIndex N =>
      fun y : EllipticCoordinateSpace N => y ij) (ellipticCoordinateLaw N v c) :=
  iIndepFun_pi (fun _ => measurable_id.aemeasurable)

/-- The coordinate covariance matrix is diagonal. -/
theorem integral_ellipticCoordinate_mul_star (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ ≤ v)
    (ij kl : EllipticCoordinateIndex N) :
    (∫ y, y ij * star (y kl) ∂ellipticCoordinateLaw N v c) =
      if ij = kl then (v : ℂ) / (N : ℕ) else 0 := by
  by_cases he : ij = kl
  · subst kl
    simpa using integral_ellipticCoordinate_mul_star_self N v c h ij
  · have hi := (ellipticCoordinateLaw_independent N v c).indepFun he
    have hs : IndepFun (fun y : EllipticCoordinateSpace N => y ij)
        (fun y => star (y kl)) (ellipticCoordinateLaw N v c) := by
      simpa only [Function.comp_def, id_eq] using hi.comp measurable_id (by fun_prop)
    rw [hs.integral_fun_mul_eq_mul_integral (continuous_apply ij).aestronglyMeasurable
      ((continuous_apply kl).star).aestronglyMeasurable,
      integral_ellipticCoordinate N v c h ij]
    simp [he]

/-- The coordinate pseudocovariance matrix is diagonal, with its signed entries. -/
theorem integral_ellipticCoordinate_mul (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ ≤ v)
    (ij kl : EllipticCoordinateIndex N) :
    (∫ y, y ij * y kl ∂ellipticCoordinateLaw N v c) =
      if ij = kl then ellipticCoordinatePseudo N c ij else 0 := by
  by_cases he : ij = kl
  · subst kl
    simpa using integral_ellipticCoordinate_mul_self N v c h ij
  · have hi := (ellipticCoordinateLaw_independent N v c).indepFun he
    rw [hi.integral_fun_mul_eq_mul_integral (continuous_apply ij).aestronglyMeasurable
      (continuous_apply kl).aestronglyMeasurable,
      integral_ellipticCoordinate N v c h ij]
    simp [he]

/-- Every reassembled matrix entry has every finite Gaussian moment. -/
theorem allFiniteLp_ellipticCoordinateReassembly_entry (N : Size) (v : ℝ) (c : ℂ)
    (i j : Fin (N : ℕ)) :
    AllFiniteLp (ellipticCoordinateLaw N v c) (fun y => ellipticCoordinateReassembly N y i j) :=
  ((allFiniteLp_ellipticProductGaussian_coordinate _ _ (i, j)).const_mul _).add
    ((allFiniteLp_ellipticProductGaussian_coordinate _ _ (j, i)).const_mul _)

/-- The reassembled matrix is centered. -/
theorem integral_ellipticCoordinateReassembly_entry (N : Size) (v : ℝ) (c : ℂ)
    (h : ‖c‖ ≤ v) (i j : Fin (N : ℕ)) :
    (∫ y, ellipticCoordinateReassembly N y i j ∂ellipticCoordinateLaw N v c) = 0 := by
  simp only [ellipticCoordinateReassembly_apply]
  have h₁ := ((allFiniteLp_ellipticProductGaussian_coordinate
    (fun _ => v / (N : ℕ)) (ellipticCoordinatePseudo N c) (i, j)).const_mul
      (ellipticCoordinateAlpha N i j) 1 (by norm_num)).integrable (by norm_num)
  have h₂ := ((allFiniteLp_ellipticProductGaussian_coordinate
    (fun _ => v / (N : ℕ)) (ellipticCoordinatePseudo N c) (j, i)).const_mul
      (ellipticCoordinateBeta N i j) 1 (by norm_num)).integrable (by norm_num)
  rw [integral_add (μ := ellipticCoordinateLaw N v c) (f := fun y : EllipticCoordinateSpace N => ellipticCoordinateAlpha N i j * y (i, j))
    (g := fun y => ellipticCoordinateBeta N i j * y (j, i)) h₁ h₂]
  simp [integral_const_mul, integral_ellipticCoordinate N v c h]

private theorem integral_linear_pair_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f g u w : Ω → ℂ)
    (hf : AllFiniteLp P f) (hg : AllFiniteLp P g) (hu : AllFiniteLp P u) (hw : AllFiniteLp P w)
    (a b d e : ℂ) :
    (∫ x, (a * f x + b * g x) * (d * u x + e * w x) ∂P) =
      a * d * (∫ x, f x * u x ∂P) + a * e * (∫ x, f x * w x ∂P) +
        (b * d * (∫ x, g x * u x ∂P) + b * e * (∫ x, g x * w x ∂P)) := by
  have hfu := ((hf.mul hu).const_mul (a * d) 1 (by norm_num)).integrable (by norm_num)
  have hfw := ((hf.mul hw).const_mul (a * e) 1 (by norm_num)).integrable (by norm_num)
  have hgu := ((hg.mul hu).const_mul (b * d) 1 (by norm_num)).integrable (by norm_num)
  have hgw := ((hg.mul hw).const_mul (b * e) 1 (by norm_num)).integrable (by norm_num)
  have heq : (fun x => (a * f x + b * g x) * (d * u x + e * w x)) =
      fun x => (a * d) * (f x * u x) + (a * e) * (f x * w x) +
        ((b * d) * (g x * u x) + (b * e) * (g x * w x)) := by
    funext x
    ring
  rw [heq,
    integral_add (f := fun x => (a * d) * (f x * u x) + (a * e) * (f x * w x))
      (g := fun x => (b * d) * (g x * u x) + (b * e) * (g x * w x))
      (hfu.add hfw) (hgu.add hgw),
    integral_add (f := fun x => (a * d) * (f x * u x))
      (g := fun x => (a * e) * (f x * w x)) hfu hfw,
    integral_add (f := fun x => (b * d) * (g x * u x))
      (g := fun x => (b * e) * (g x * w x)) hgu hgw]
  simp only [integral_const_mul]

private theorem reassembly_covariance_coefficients (N : Size) (i j k l : Fin (N : ℕ)) (s : ℂ) :
    ellipticCoordinateAlpha N i j * ellipticCoordinateAlpha N k l *
      (if (i, j) = (k, l) then s else 0) +
    ellipticCoordinateAlpha N i j * ellipticCoordinateBeta N k l *
      (if (i, j) = (l, k) then s else 0) +
    (ellipticCoordinateBeta N i j * ellipticCoordinateAlpha N k l *
      (if (j, i) = (k, l) then s else 0) +
    ellipticCoordinateBeta N i j * ellipticCoordinateBeta N k l *
      (if (j, i) = (l, k) then s else 0)) =
    s * (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
  have hs := ellipticCoordinateScale_sq
  grind [ellipticCoordinateAlpha, ellipticCoordinateBeta]

private theorem reassembly_pseudocovariance_coefficients (N : Size)
    (i j k l : Fin (N : ℕ)) (c : ℂ) :
    ellipticCoordinateAlpha N i j * ellipticCoordinateAlpha N k l *
      (if (i, j) = (k, l) then (if i ≤ j then c else -c) else 0) +
    ellipticCoordinateAlpha N i j * ellipticCoordinateBeta N k l *
      (if (i, j) = (l, k) then (if i ≤ j then c else -c) else 0) +
    (ellipticCoordinateBeta N i j * ellipticCoordinateAlpha N k l *
      (if (j, i) = (k, l) then (if j ≤ i then c else -c) else 0) +
    ellipticCoordinateBeta N i j * ellipticCoordinateBeta N k l *
      (if (j, i) = (l, k) then (if j ≤ i then c else -c) else 0)) =
    c * (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  have hs := ellipticCoordinateScale_sq
  grind [ellipticCoordinateAlpha, ellipticCoordinateBeta]

/-- The reassembled conjugated second moments have precisely the matrix covariance tensor. -/
theorem integral_ellipticCoordinateReassembly_mul_star (N : Size) (v : ℝ) (c : ℂ)
    (h : ‖c‖ ≤ v) (i j k l : Fin (N : ℕ)) :
    (∫ y, ellipticCoordinateReassembly N y i j * star (ellipticCoordinateReassembly N y k l)
      ∂ellipticCoordinateLaw N v c) =
      (v : ℂ) / (N : ℕ) * (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
  have hc (q : EllipticCoordinateIndex N) :
      AllFiniteLp (ellipticCoordinateLaw N v c) (fun y => y q) :=
    allFiniteLp_ellipticProductGaussian_coordinate _ _ q
  simp only [ellipticCoordinateReassembly_apply, star_add, star_mul,
    star_ellipticCoordinateAlpha, star_ellipticCoordinateBeta]
  simp_rw [mul_comm (star _) (ellipticCoordinateAlpha N k l),
    mul_comm (star _) (ellipticCoordinateBeta N k l)]
  rw [integral_linear_pair_mul (ellipticCoordinateLaw N v c)
    (fun y => y (i, j)) (fun y => y (j, i))
    (fun y => star (y (k, l))) (fun y => star (y (l, k)))
    (hc _) (hc _) (hc _).star (hc _).star]
  simp_rw [integral_ellipticCoordinate_mul_star N v c h]
  exact reassembly_covariance_coefficients N i j k l _

/-- The reassembled unconjugated second moments have precisely the transpose covariance tensor. -/
theorem integral_ellipticCoordinateReassembly_mul (N : Size) (v : ℝ) (c : ℂ)
    (h : ‖c‖ ≤ v) (i j k l : Fin (N : ℕ)) :
    (∫ y, ellipticCoordinateReassembly N y i j * ellipticCoordinateReassembly N y k l
      ∂ellipticCoordinateLaw N v c) =
      c / (N : ℕ) * (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  have hc (q : EllipticCoordinateIndex N) :
      AllFiniteLp (ellipticCoordinateLaw N v c) (fun y => y q) :=
    allFiniteLp_ellipticProductGaussian_coordinate _ _ q
  simp only [ellipticCoordinateReassembly_apply]
  rw [integral_linear_pair_mul (ellipticCoordinateLaw N v c)
    (fun y => y (i, j)) (fun y => y (j, i)) (fun y => y (k, l)) (fun y => y (l, k))
    (hc _) (hc _) (hc _) (hc _)]
  simp_rw [integral_ellipticCoordinate_mul N v c h]
  simpa only [ellipticCoordinatePseudo, ite_div, neg_div] using
    reassembly_pseudocovariance_coefficients N i j k l (c / (N : ℕ))

/-- The independent-coordinate construction realizes the full matrix
Gaussian contract, including singular covariance and zero variance. -/
theorem ellipticCoordinateReassembly_elliptic (N : Size) (v : ℝ) (c : ℂ)
    (h : ‖c‖ ≤ v) :
    EllipticGaussian (ellipticCoordinateLaw N v c) N v c (ellipticCoordinateReassembly N) where
  measurable := (ellipticCoordinateReassembly N).continuous.measurable
  jointly_real_gaussian := ellipticCoordinateReassembly_isGaussian N v c
  centered := integral_ellipticCoordinateReassembly_entry N v c h
  covariance := integral_ellipticCoordinateReassembly_mul_star N v c h
  pseudocovariance := integral_ellipticCoordinateReassembly_mul N v c h

/-- The independent-coordinate model has exactly the already-constructed canonical matrix law. -/
theorem ellipticCoordinateLaw_map_reassembly (N : Size) (v : ℝ) (c : ℂ) (h : ‖c‖ ≤ v) :
    (ellipticCoordinateLaw N v c).map (ellipticCoordinateReassembly N) =
      finiteEllipticGaussianLaw N v c :=
  (ellipticCoordinateReassembly_elliptic N v c h).map_eq_finiteEllipticGaussianLaw

/-- At the real covariance boundary this actual coordinate construction has the normalized GUE law. -/
theorem ellipticCoordinateLaw_map_real_boundary (N : Size) (v : ℝ) (hv : 0 ≤ v) :
    (ellipticCoordinateLaw N v (v : ℂ)).map (ellipticCoordinateReassembly N) = finiteGUELaw N v := by
  rw [ellipticCoordinateLaw_map_reassembly N v (v : ℂ)
    (by simp [Complex.norm_real, abs_of_nonneg hv]), finiteEllipticGaussianLaw_real_boundary N v hv]

end HeatFlow
