module

public import HeatFlow.EllipticLogPotentialCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Polar integration in a translated unit disk and its even angular weight. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Real
open scoped Topology
namespace HeatFlow

/-- The radial cutoff of the unit disk centered at u along a unit vector w. -/
def translatedDiskRadius (u w : ℂ) : ℝ :=
  (u * star w).re + Real.sqrt (1 - ‖u‖^2 + (u * star w).re^2)

theorem continuous_translatedDiskRadius (u : ℂ) : Continuous (translatedDiskRadius u) := by
  unfold translatedDiskRadius
  fun_prop

private theorem translatedDisk_discriminant (u w : ℂ) (hu : ‖u‖ < 1) :
    0 < 1 - ‖u‖^2 + (u * star w).re^2 := by
  nlinarith [sq_nonneg (u*star w).re, norm_nonneg u]

theorem translatedDiskRadius_pos (u w : ℂ) (hu : ‖u‖ < 1) : 0 < translatedDiskRadius u w := by
  have hs := Real.sq_sqrt (translatedDisk_discriminant u w hu).le
  have hp := Real.sqrt_nonneg (1-‖u‖^2+(u*star w).re^2)
  unfold translatedDiskRadius
  nlinarith [norm_nonneg u]

private theorem norm_sq_scaled_unit_sub (u w : ℂ) (hw : ‖w‖ = 1) (r : ℝ) :
    ‖(r : ℂ)*w-u‖^2 = r^2 - 2*r*(u*star w).re + ‖u‖^2 := by
  have he : (((r : ℂ)*w)*star u).re = r*(u*star w).re := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq w, hw, one_pow, mul_one]
  rw [← Complex.star_def, he, Complex.normSq_eq_norm_sq]
  ring

/-- The exact positive radial boundary of a translated unit disk. -/
theorem scaled_unit_mem_translatedDisk_iff (u w : ℂ) (hu : ‖u‖ < 1) (hw : ‖w‖ = 1)
    (r : ℝ) (hr : 0 < r) :
    (r : ℂ)*w ∈ ball u 1 ↔ r < translatedDiskRadius u w := by
  have hs := Real.sq_sqrt (translatedDisk_discriminant u w hu).le
  have hp := Real.sqrt_nonneg (1-‖u‖^2+(u*star w).re^2)
  have hR := translatedDiskRadius_pos u w hu
  have ha : (u*star w).re - Real.sqrt (1-‖u‖^2+(u*star w).re^2) < 0 := by
    nlinarith [norm_nonneg u]
  rw [mem_ball, dist_eq_norm]
  have hnorm := norm_sq_scaled_unit_sub u w hw r
  change ‖(r : ℂ)*w-u‖ < 1 ↔ r < translatedDiskRadius u w
  unfold translatedDiskRadius at *
  constructor <;> intro h
  · nlinarith [norm_nonneg ((r : ℂ)*w-u)]
  · nlinarith [norm_nonneg ((r : ℂ)*w-u)]

/-- Opposite rays have the elementary quadratic radial weight. -/
theorem translatedDiskRadius_sq_add_neg (u w : ℂ) (hu : ‖u‖ < 1) :
    (translatedDiskRadius u w)^2 + (translatedDiskRadius u (-w))^2 =
      2 * (1 - ‖u‖^2 + 2*(u*star w).re^2) := by
  have hs := Real.sq_sqrt (translatedDisk_discriminant u w hu).le
  simp only [translatedDiskRadius, star_neg, mul_neg, Complex.neg_re, neg_sq]
  nlinarith

/-- On unit vectors the symmetrized radial weight is precisely the second Fourier mode. -/
theorem translatedDiskAngularWeight_eq (u w : ℂ) (hw : ‖w‖ = 1) :
    1 - ‖u‖^2 + 2*(u*star w).re^2 = 1 + (u^2*star (w^2)).re := by
  have hw' : w.re^2+w.im^2 = 1 := by
    simpa only [Complex.normSq_apply, hw, one_pow, pow_two, mul_one] using
      (Complex.normSq_eq_norm_sq w)
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, pow_two]
  nlinarith [congrArg (fun t : ℝ => u.re^2*t) hw', congrArg (fun t : ℝ => u.im^2*t) hw']

/-- The genuine polar-coordinate formula for an angular integrand on a translated disk.
The radial identity is explicit, so no choice of principal argument is involved. -/
theorem integral_translatedDisk_of_radialAngular (u : ℂ) (hu : ‖u‖ < 1)
    (F : ℂ → ℝ) (hF : Measurable F) (hFI : IntegrableOn F (ball u 1) volume)
    (g : ℝ → ℝ) (hrad : ∀ r : ℝ, 0 < r → ∀ θ : ℝ, F (circleMap 0 r θ) = g θ) :
    (∫ w in ball u 1, F w) = ∫ θ in Ioo (-Real.pi) Real.pi,
      g θ * (translatedDiskRadius u (circleMap 0 1 θ))^2 / 2 := by
  let G := (ball u 1).indicator F
  have hG : Integrable G volume := hFI.integrable_indicator measurableSet_ball
  have hp := integrable_polar_pullback (hF.indicator measurableSet_ball) hG
  have hp' : IntegrableOn (fun p : ℝ × ℝ => p.1 * G (circleMap 0 p.1 p.2))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    apply hp.congr_fun _ (measurableSet_Ioi.prod measurableSet_Ioo)
    rintro ⟨r,θ⟩ _
    change r * G (Complex.polarCoord.symm (r,θ)) = r * G (circleMap 0 r θ)
    rw [complex_polar_symm_eq_circleMap]
  have hint := hp'
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  calc
    _ = ∫ w, G w := (integral_indicator measurableSet_ball).symm
    _ = ∫ p in polarCoord.target, p.1 * G (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm G).symm
    _ = ∫ p in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, p.1 * G (circleMap 0 p.1 p.2) := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      rintro ⟨r,θ⟩ _
      change r * G (Complex.polarCoord.symm (r,θ)) = r * G (circleMap 0 r θ)
      rw [complex_polar_symm_eq_circleMap]
    _ = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioi 0, r * G (circleMap 0 r θ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ _
      let R := translatedDiskRadius u (circleMap 0 1 θ)
      change (∫ r in Ioi 0, r * G (circleMap 0 r θ)) = g θ * R^2 / 2
      have hR : 0 < R := translatedDiskRadius_pos u _ hu
      have hw : ‖circleMap 0 1 θ‖ = 1 := by simp
      have hmem (r : ℝ) (hr : 0 < r) : circleMap 0 r θ ∈ ball u 1 ↔ r < R := by
        have hs : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by simp [circleMap_zero]
        rw [hs]
        exact scaled_unit_mem_translatedDisk_iff u _ hu hw r hr
      have he : (∫ r in Ioi 0, r * G (circleMap 0 r θ)) =
          ∫ r in Ioo 0 R, r * g θ := by
        calc
          _ = ∫ r in Ioi 0, (Ioo 0 R).indicator (fun r => r*g θ) r := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro r hr
            change r * G (circleMap 0 r θ) = (Ioo 0 R).indicator (fun r => r*g θ) r
            by_cases hm : r < R
            · rw [Set.indicator_of_mem (show r ∈ Ioo (0 : ℝ) R from ⟨hr,hm⟩)]
              change r * (ball u 1).indicator F (circleMap 0 r θ) = r*g θ
              rw [Set.indicator_of_mem ((hmem r hr).mpr hm), hrad r hr θ]
            · rw [Set.indicator_of_notMem (show r ∉ Ioo (0 : ℝ) R from fun h => hm h.2)]
              change r * (ball u 1).indicator F (circleMap 0 r θ) = 0
              rw [Set.indicator_of_notMem (fun h => hm ((hmem r hr).mp h)), mul_zero]
          _ = _ := by
            rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (show Ioo (0 : ℝ) R ⊆ Ioi 0 from fun r hr => hr.1)]
      rw [he, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hR.le, integral_id]
      ring

private theorem circleAverage_comp_neg (f : ℂ → ℝ) :
    circleAverage (fun w => f (-w)) 0 1 = circleAverage f 0 1 := by
  calc
    _ = circleAverage f 0 (-1) := by
      conv_rhs => rw [circleAverage_eq_circleAverage_zero_one]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, add_zero]
    _ = _ := circleAverage_neg_radius

/-- The translated-disk polar formula for a positive-real homogeneous angular kernel. -/
theorem integral_translatedDisk_homogeneous (u : ℂ) (hu : ‖u‖ < 1)
    (F : ℂ → ℝ) (hF : Measurable F) (hFI : IntegrableOn F (ball u 1) volume)
    (hhom : ∀ r : ℝ, 0 < r → ∀ w : ℂ, ‖w‖ = 1 → F ((r : ℂ)*w) = F w) :
    (∫ w in ball u 1, F w) = Real.pi *
      circleAverage (fun w => F w * (translatedDiskRadius u w)^2) 0 1 := by
  have hrad (r : ℝ) (hr : 0 < r) (θ : ℝ) : F (circleMap 0 r θ) = F (circleMap 0 1 θ) := by
    have he : circleMap 0 r θ = (r : ℂ)*circleMap 0 1 θ := by simp [circleMap_zero]
    rw [he]
    exact hhom r hr _ (by simp)
  rw [integral_translatedDisk_of_radialAngular u hu F hF hFI _ hrad]
  calc
    _ = (1/2 : ℝ) * ∫ θ in Ioo (-Real.pi) Real.pi,
        (fun w => F w * (translatedDiskRadius u w)^2) (circleMap 0 1 θ) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ _
      change F (circleMap 0 1 θ) * (translatedDiskRadius u (circleMap 0 1 θ))^2 / 2 =
        (1/2 : ℝ) * (F (circleMap 0 1 θ) * (translatedDiskRadius u (circleMap 0 1 θ))^2)
      ring
    _ = _ := by
      rw [integral_angle_eq_circleAverage (fun w => F w * (translatedDiskRadius u w)^2) 1]
      ring

/-- Opposite rays reduce every even angular integrand to exactly the second Fourier weight. -/
theorem circleAverage_translatedDiskRadius_even (u : ℂ) (hu : ‖u‖ < 1)
    (F : ℂ → ℝ) (heven : ∀ w, F (-w) = F w)
    (hcont : ContinuousOn F (sphere (0 : ℂ) 1)) :
    circleAverage (fun w => F w * (translatedDiskRadius u w)^2) 0 1 =
      circleAverage (fun w => F w * (1 + (u^2*star (w^2)).re)) 0 1 := by
  let q : ℂ → ℝ := fun w => F w * (translatedDiskRadius u w)^2
  have hq : CircleIntegrable q 0 1 :=
    (hcont.mul ((continuous_translatedDiskRadius u).pow 2).continuousOn).circleIntegrable (by norm_num)
  have hqn : CircleIntegrable (fun w => q (-w)) 0 1 := by
    have hc : ContinuousOn (fun w => F w * (translatedDiskRadius u (-w))^2) (sphere (0 : ℂ) 1) :=
      hcont.mul (((continuous_translatedDiskRadius u).comp continuous_neg).pow 2).continuousOn
    convert hc.circleIntegrable (by norm_num : (0 : ℝ) ≤ 1) using 1
    funext w
    simp only [q, heven]
  have hsum : circleAverage (fun w => q w + q (-w)) 0 1 =
      2 * circleAverage q 0 1 := by
    rw [circleAverage_fun_add hq hqn, circleAverage_comp_neg]
    ring
  have hsum' : circleAverage (fun w => q w + q (-w)) 0 1 =
      2 * circleAverage (fun w => F w * (1 + (u^2*star (w^2)).re)) 0 1 := by
    calc
      _ = circleAverage (fun w => (2 : ℝ) • (F w * (1 + (u^2*star (w^2)).re))) 0 1 := by
        apply circleAverage_congr_sphere
        intro w hw
        have hw' : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right, abs_one] using hw
        have hR := translatedDiskRadius_sq_add_neg u w hu
        rw [translatedDiskAngularWeight_eq u w hw'] at hR
        change F w * (translatedDiskRadius u w)^2 + F (-w) * (translatedDiskRadius u (-w))^2 = _
        rw [heven]
        simp only [smul_eq_mul]
        nlinarith [congrArg (fun t : ℝ => F w*t) hR]
      _ = _ := by rw [circleAverage_fun_smul]; rfl
  change circleAverage q 0 1 = _
  linarith

/-- The exact even homogeneous translated-disk identity used for the ellipse potential.
The right side matches the source's quadratic/Fourier calculation. -/
theorem integral_translatedDisk_homogeneous_even (u : ℂ) (hu : ‖u‖ < 1)
    (F : ℂ → ℝ) (hF : Measurable F) (hFI : IntegrableOn F (ball u 1) volume)
    (hhom : ∀ r : ℝ, 0 < r → ∀ w : ℂ, ‖w‖ = 1 → F ((r : ℂ)*w) = F w)
    (heven : ∀ w, F (-w) = F w) (hcont : ContinuousOn F (sphere (0 : ℂ) 1)) :
    (∫ w in ball u 1, F w) = Real.pi *
      circleAverage (fun w => F w * (1 + (u^2*star (w^2)).re)) 0 1 := by
  rw [integral_translatedDisk_homogeneous u hu F hF hFI hhom,
    circleAverage_translatedDiskRadius_even u hu F heven hcont]

end HeatFlow
