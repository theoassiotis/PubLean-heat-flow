module

public import OV.HermitianBorderVolume
public import OV.ComplexRadial

/-! # Lebesgue measure of complex squared radii

Each complex coordinate contributes exactly pi, not 2*pi, when its squared
modulus (rather than half the squared modulus) is used as a border residue.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace OV.MatrixModel

theorem square_image_Ioi : (fun r : ℝ => r^2) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact sq_pos_of_pos hr
  · intro ht
    exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩

theorem lintegral_square (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2*r) * f (r^2) = ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => u^2) (2*r) (Ioi 0) r := by
    intro r _
    convert ((hasDerivAt_id r).pow 2).hasDerivWithinAt using 1 <;> first | rfl | simp
  have hi : InjOn (fun r : ℝ => r^2) (Ioi 0) := by
    intro r hr s hs he
    have hr0 : 0 < r := hr
    have hs0 : 0 < s := hs
    nlinarith
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi f
  rw [square_image_Ioi] at he
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |2*r| * f (r^2) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [abs_of_pos (mul_pos (by norm_num) hr)]
    _ = _ := he.symm

theorem complex_squaredRadius_lintegral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : ℂ, f (‖z‖^2) = ENNReal.ofReal Real.pi * ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (p.1^2)) := by fun_prop
  calc
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * f (p.1^2) := by
      rw [← Complex.lintegral_comp_polarCoord_symm]
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p _
      change ENNReal.ofReal p.1 * f (‖Complex.polarCoord.symm p‖^2) = _
      rw [Complex.norm_polarCoord_symm, sq_abs]
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ _θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * f (r^2) := setLIntegral_prod _ hm.aemeasurable
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * f (r^2) := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
      rw [lintegral_mul_const _ (by fun_prop)]
      exact mul_comm _ _
    _ = ENNReal.ofReal Real.pi * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2*r) * f (r^2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le]
      congr 2
      ring
    _ = _ := by rw [lintegral_square]

theorem complex_squaredRadius_volume :
    (volume : Measure ℂ).map (fun z : ℂ => ‖z‖^2) =
      ENNReal.ofReal Real.pi • (volume : Measure ℝ).restrict (Ioi 0) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop), lintegral_smul_measure]
  exact complex_squaredRadius_lintegral hf

/-- Joint squared radii retain the pi factor in every independent coordinate. -/
theorem complex_squaredRadii_volume (N : ℕ) :
    (volume : Measure (Fin N → ℂ)).map (fun v : Fin N → ℂ => fun i => ‖v i‖^2) =
      Measure.pi (fun _ : Fin N => ENNReal.ofReal Real.pi •
        (volume : Measure ℝ).restrict (Ioi 0)) := by
  have : SigmaFinite ((volume : Measure ℂ).map (fun z : ℂ => ‖z‖^2)) := by
    rw [complex_squaredRadius_volume]
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
    refine ⟨⟨⟨spanningSets ν, fun _ => trivial, fun n => ?_, iUnion_spanningSets ν⟩⟩⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top ν n)
  have he := Measure.pi_map_pi (μ := fun _ : Fin N => (volume : Measure ℂ))
    (f := fun _ : Fin N => fun z : ℂ => ‖z‖^2) (fun _ => (by fun_prop : Measurable (fun z : ℂ => ‖z‖^2)).aemeasurable)
  simp_rw [complex_squaredRadius_volume] at he
  exact he

end OV.MatrixModel
