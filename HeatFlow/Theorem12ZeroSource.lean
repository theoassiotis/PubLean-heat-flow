module

public import HeatFlow.CanonicalBoundaryLimit
public import HeatFlow.Statements

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace HeatFlow

/-- The Theorem 1.2 specialized to the identically zero deterministic
source and its point-mass limit. Both almost-sure conclusions hold for arbitrary
couplings, every positive variance and all permitted Gaussian covariances. -/
theorem theorem12_zero_source {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : ℝ) (u c₀ : ℂ)
    (bN : Size → ℂ) (b : ℂ) (Z₀ Z₁ : RandomMatrixSequence Ω) :
    Draft.theorem12Target P s u c₀ (fun _ => 0) (diracProba (0 : ℝ)) bN b Z₀ Z₁ := by
  unfold Draft.theorem12Target
  intro hs hu _ _ _ _ hb hZ₀ hZ₁
  dsimp only
  let r := Real.sqrt s
  let a : ℂ := u * (r : ℂ)
  let X₀ : RandomMatrixSequence Ω := fun N ω => a⁻¹ • Z₀ N ω
  let X₁ : RandomMatrixSequence Ω := fun N ω => a⁻¹ • Z₁ N ω
  let c₁ := (s : ℂ) * u ^ 2
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrsq : r ^ 2 = s := Real.sq_sqrt hs.le
  have hrsqC : (r : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast hrsq
  have hu0 : u ≠ 0 := by intro he; simp [he] at hu
  have ha0 : a ≠ 0 := mul_ne_zero hu0 hrC
  have hac : a ^ 2 = c₁ := by
    dsimp only [a, c₁]
    rw [mul_pow, hrsqC, mul_comm]
  have hvar : Complex.normSq a⁻¹ * s = 1 := by
    simp only [a, Complex.normSq_eq_norm_sq, norm_inv, norm_mul, hu, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, inv_pow, hrsq]
    exact inv_mul_cancel₀ hs.ne'
  have hcoef (c : ℂ) : (a⁻¹) ^ 2 * c = c / a ^ 2 := by field_simp [ha0]
  have hX₀ (N : Size) : EllipticGaussian P N 1 (c₀ / a ^ 2) (X₀ N) := by
    have he : X₀ N = (fun ω i j => a⁻¹ * Z₀ N ω i j) := by funext ω i j; rfl
    rw [he]
    simpa only [hvar, hcoef] using (hZ₀ N).smul a⁻¹
  have hX₁ (N : Size) : EllipticGaussian P N 1 1 (X₁ N) := by
    have hc : (a⁻¹) ^ 2 * c₁ = (1 : ℂ) := by
      rw [hcoef, ← hac, div_self (pow_ne_zero 2 ha0)]
    have he : X₁ N = (fun ω i j => a⁻¹ * Z₁ N ω i j) := by funext ω i j; rfl
    rw [he]
    have h := (hZ₁ N).smul a⁻¹
    change EllipticGaussian P N (Complex.normSq a⁻¹ * s) ((a⁻¹) ^ 2 * c₁)
      (fun ω i j => a⁻¹ * Z₁ N ω i j) at h
    simpa only [hvar, hc] using h
  have hheat := ae_covarianceHeat_zero_source_boundary_one P (c₀ / a ^ 2) X₀ hX₀
  have htarget := ae_canonicalGUE_eigenvalueMeasure_weakly_one P X₁ hX₁
  let μ : ProbabilityMeasure ℝ := ⟨semicircleMeasure s, semicircleMeasure_probability s hs⟩
  have hadd : SemicircleAddition ((diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ)
      s (μ : Measure ℝ) := semicircleAddition_dirac_zero s hs
  refine ⟨μ, hadd, fun ν hν => ProbabilityMeasure.toMeasure_injective (hν.probability_unique hadd), ?_⟩
  have hlim : ((semicircleMeasure 1).map Complex.ofReal).map (fun z => b + a * z) =
      affineReal b u (μ : Measure ℝ) := by
    change _ = (semicircleMeasure s).map (fun x : ℝ => b + u * (x : ℂ))
    rw [Measure.map_map (by fun_prop) Complex.measurable_ofReal,
      ← semicircleMeasure_map_sqrt s hs, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp only [Function.comp_apply, Complex.ofReal_mul, a, r]
    ring
  have hcdiv : c₁ / a ^ 2 = 1 := by rw [← hac, div_self (pow_ne_zero 2 ha0)]
  have hscalar (N : Size) : Matrix.scalar (Fin (N : ℕ)) (bN N) = bN N • (1 : Mat N) := by
    ext i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  filter_upwards [hheat, htarget] with ω hh ht
  constructor
  · have hm := hh.moving_affine (fun N => isProbabilityMeasure_zeroMeasure_heat_charpoly N
      (c₀ / a ^ 2 - 1) (X₀ N ω)) (by infer_instance) hb (tendsto_const_nhds (x := a))
    have he (N : Size) : zeroMeasure N (covarianceHeat N c₀ c₁
        (bN N • (1 : Mat N) + Z₀ N ω).charpoly) =
        (zeroMeasure N (covarianceHeat N (c₀ / a ^ 2) 1 (X₀ N ω).charpoly)).map
          (fun z => bN N + a * z) := by
      have h := zeroMeasure_covarianceHeat_charpoly_affine N (X₀ N ω) c₀ c₁ a (bN N) ha0
      simpa only [X₀, hscalar, smul_smul, mul_inv_cancel₀ ha0, one_smul, hcdiv] using h
    simpa only [smul_zero, add_zero, ← he, hlim] using hm
  · have hm := ht.moving_affine (fun N => isProbabilityMeasure_eigenvalueMeasure N (X₁ N ω))
      (by infer_instance) hb (tendsto_const_nhds (x := a))
    have he (N : Size) : eigenvalueMeasure N (bN N • (1 : Mat N) + Z₁ N ω) =
        (eigenvalueMeasure N (X₁ N ω)).map (fun z => bN N + a * z) := by
      have h := eigenvalueMeasure_affine_of_ne_zero N (X₁ N ω) a (bN N) ha0
      simpa only [X₁, hscalar, smul_smul, mul_inv_cancel₀ ha0, one_smul] using h
    simpa only [smul_zero, add_zero, ← he, hlim] using hm

end HeatFlow
