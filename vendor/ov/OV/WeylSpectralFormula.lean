module

public import OV.WeylSpectralStep

/-! # Weyl integration for independently normalized Hermitian entries

There is no unspecified Haar/Lebesgue scalar: the real diagonal and planar
complex upper entries carry their usual Lebesgue measures. The decreasing
chamber has multiplicity one.
-/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.MatrixModel

open OV.Orbital

noncomputable def weylConstant : ℕ → ℝ≥0∞
  | 0 => 1
  | N + 1 => weylConstant N * ((ENNReal.ofReal Real.pi)^N * ENNReal.ofReal (1 / (N.factorial : ℝ)))

@[simp] theorem weylConstant_zero : weylConstant 0 = 1 := rfl

@[simp] theorem weylConstant_succ (N : ℕ) : weylConstant (N + 1) =
    weylConstant N * ((ENNReal.ofReal Real.pi)^N * ENNReal.ofReal (1 / (N.factorial : ℝ))) := rfl

theorem weylConstant_pos (N : ℕ) : 0 < weylConstant N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [weylConstant_succ]
    exact ENNReal.mul_pos_iff.mpr ⟨ih, ENNReal.mul_pos_iff.mpr
      ⟨ENNReal.pow_pos (ENNReal.ofReal_pos.mpr Real.pi_pos) _,
       ENNReal.ofReal_pos.mpr (one_div_pos.mpr (by exact_mod_cast Nat.factorial_pos N))⟩⟩

theorem weylConstant_ne_top (N : ℕ) : weylConstant N ≠ ⊤ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [weylConstant_succ]
    exact ENNReal.mul_ne_top ih (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)

theorem hermitianLebesgue_zero : hermitianLebesgue 0 = Measure.dirac (rawDiagonal (0 : Fin 0 → ℝ)) := by
  let : IsEmpty (StrictUpperIndex 0) := ⟨fun i => Fin.elim0 i.val.1⟩
  rw [hermitianLebesgue, hermitianEntryVolume, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ),
    Measure.volume_pi_eq_dirac (0 : StrictUpperIndex 0 → ℂ), Measure.dirac_prod_dirac,
    Measure.map_dirac' (continuous_fromEntryCoordinates 0).measurable]
  congr 1
  apply Subtype.ext
  ext i
  exact Fin.elim0 i

/-- Spectral Weyl integration, including arbitrary nonnegative Borel tests.
Repeated spectra are included on the matrix side; the theorem shows their
Lebesgue measure is zero, rather than assuming simple spectrum. -/
theorem lintegral_hermitianLebesgue_spectrum (N : ℕ)
    (f : (Fin N → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ A, f (eigenvalues A).x ∂hermitianLebesgue N =
      weylConstant N * ∫⁻ x in {x : Fin N → ℝ | StrictAnti x}, vandermondeNN x ^ 2 * f x := by
  induction N with
  | zero =>
    have hs : {x : Fin 0 → ℝ | StrictAnti x} = Set.univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro i
      exact Fin.elim0 i
    rw [hermitianLebesgue_zero, lintegral_dirac]
    rw [weylConstant_zero, hs, Measure.restrict_univ, one_mul,
      Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
    simp only [vandermondeNN, Matrix.det_isEmpty, abs_one, ENNReal.ofReal_one, one_pow, one_mul]
    rw [lintegral_dirac]
    congr 1
    exact Subsingleton.elim _ _
  | succ N ih =>
    have hspec : Measurable (fun A : Hermitian (N + 1) => f (eigenvalues A).x) :=
      hf.comp (Tuple.measurable_x.comp (measurable_eigenvalues (N + 1)))
    rw [lintegral_hermitianLebesgue_border N _ hspec]
    have he (A : Hermitian N) :
        (∫⁻ v : Fin N → ℂ, ∫⁻ t : ℝ, f (eigenvalues (borderHermitian A v t)).x) =
          spectralBorderIntegral f (eigenvalues A).x := lintegral_border_eq_diagonal A f hf
    simp_rw [he]
    rw [ih _ (measurable_spectralBorderIntegral f hf), lintegral_spectralBorderIntegral N f hf,
      weylConstant_succ]
    simp only [mul_assoc]

/-- Exact raw ordered-eigenvalue pushforward. -/
theorem hermitianLebesgue_map_spectrum (N : ℕ) :
    (hermitianLebesgue N).map (fun A => (eigenvalues A).x) =
      weylConstant N • ((volume : Measure (Fin N → ℝ)).restrict {x | StrictAnti x}).withDensity
        (fun x => vandermondeNN x ^ 2) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hspec : Measurable (fun A : Hermitian N => (eigenvalues A).x) :=
    Tuple.measurable_x.comp (measurable_eigenvalues N)
  rw [lintegral_map hf hspec,
    lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _
      ((measurable_vandermondeNN N).pow_const 2) hf]
  simpa only [smul_eq_mul, Pi.mul_apply] using lintegral_hermitianLebesgue_spectrum N f hf

end OV.MatrixModel
