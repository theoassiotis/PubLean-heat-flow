module

public import OV.HermitianBorderSpectrum
public import OV.ComplexVectorVolume

/-! # Reverse interlacing coordinates for the one-step Weyl integral -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

theorem lintegral_reverseRootMap {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (g : (Fin (N + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ r in HuaDomain N, g r = ∫⁻ y in UpperGapCoordinates x,
      ENNReal.ofReal (|(Matrix.vandermonde y).det| / |(Matrix.vandermonde x.x).det|) * g (reverseRootMap x y) := by
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin (N + 1) → ℝ))) (isOpen_upperGapCoordinates x).measurableSet
    (fun y _ => (hasFDerivAt_reverseRootMap x y).hasFDerivWithinAt) (reverseRootMap_injOn x hx) g
  rw [reverseRootMap_image x hx] at he
  rw [show HuaDomain N = {r | ∀ i : Fin N, 0 < r i.castSucc} from rfl]
  rw [he]
  apply setLIntegral_congr_fun (isOpen_upperGapCoordinates x).measurableSet
  intro y hy
  dsimp only
  rw [abs_det_reverseRootDerivative x hx y hy]

end OV.Orbital

namespace OV.MatrixModel

open OV.Orbital

noncomputable def radialBorder {N : ℕ} (x : Tuple N) (r : Fin N → ℝ) (t : ℝ) : Hermitian (N + 1) :=
  borderHermitian (diagonal x) (fun i => (Real.sqrt (r i) : ℂ)) t

theorem continuous_radialBorder (N : ℕ) (x : Tuple N) :
    Continuous (fun p : (Fin N → ℝ) × ℝ => radialBorder x p.1 p.2) := by
  have hv : Continuous (fun p : (Fin N → ℝ) × ℝ => fun i => (Real.sqrt (p.1 i) : ℂ)) := by
    apply continuous_pi
    intro i
    exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((continuous_apply i).comp continuous_fst))
  exact (continuous_borderHermitian N).comp (continuous_const.prodMk (hv.prodMk continuous_snd))

theorem eigenvalues_border_radial {N : ℕ} (x : Tuple N) (v : Fin N → ℂ) (t : ℝ) :
    eigenvalues (borderHermitian (diagonal x) v t) = eigenvalues (radialBorder x (fun i => ‖v i‖^2) t) := by
  apply eigenvalues_eq_of_charpoly_eq
  rw [charpoly_border_diagonal, radialBorder, charpoly_border_diagonal]
  congr 2
  funext i
  rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (sq_nonneg _), Complex.normSq_eq_norm_sq]

theorem radialBorder_reverseRootMap {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    (eigenvalues (radialBorder x (fun i => reverseRootMap x y i.castSucc)
      (reverseRootMap x y (Fin.last N)))).x = y := by
  have hr := reverseRootMap_positive_residues x hx y hy
  have hs (i : Fin N) : Complex.normSq ((Real.sqrt (reverseRootMap x y i.castSucc) : ℝ) : ℂ) =
      reverseRootMap x y i.castSucc := by
    rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (hr i).le]
  have hn (i : Fin N) : ((Real.sqrt (reverseRootMap x y i.castSucc) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hr i)).ne'
  have he := eigenvalues_border_diagonal x hx _ hn (reverseRootMap x y (Fin.last N))
  change (eigenvalues (radialBorder x _ _)) = _ at he
  have hf : (fun i : Fin N => Complex.normSq ((Real.sqrt (reverseRootMap x y i.castSucc) : ℝ) : ℂ)) =
      fun i => reverseRootMap x y i.castSucc := funext hs
  simp only [hf] at he
  exact (congrArg Tuple.x he).trans (borderedRoots_reverseRootMap x hx y hy)

end OV.MatrixModel
