module

public import HeatFlow.PasturDensity
public import HeatFlow.MeanHermitianEigenvalues
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Weak-limit receivers for the scalar Pastur equation. The residual is an
explicit analytic input; finite-matrix estimates are not assumed implicitly. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology

namespace HeatFlow

/-- Weak convergence permits a varying spectral parameter as long as its
imaginary part stays uniformly positive. -/
theorem Weakly.tendsto_cauchyTransform_moving
    {ι : Type*} {l : Filter ι} (μn : ι → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) (hμ : Weakly l (fun n => (μn n : Measure ℝ)) μ)
    (w : ι → ℂ) (w₀ : ℂ) (hw : Tendsto w l (𝓝 w₀)) (hw₀ : 0 < w₀.im)
    (δ : ℝ) (hδ : 0 < δ) (hwi : ∀ᶠ n in l, δ ≤ (w n).im) :
    Tendsto (fun n => cauchyTransform (μn n) (w n)) l (𝓝 (cauchyTransform μ w₀)) := by
  have hb : ∀ᶠ n in l,
      ‖cauchyTransform (μn n) (w n) - cauchyTransform (μn n) w₀‖ ≤
        ‖w n - w₀‖ * (δ⁻¹ * w₀.im⁻¹) := by
    filter_upwards [hwi] with n hn
    apply (norm_cauchyTransform_sub_le (μn n) (w n) w₀ (hδ.trans_le hn) hw₀).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hn) (inv_nonneg.mpr hw₀.le)
  have hd : Tendsto (fun n => cauchyTransform (μn n) (w n) - cauchyTransform (μn n) w₀)
      l (𝓝 0) := by
    apply squeeze_zero_norm' hb
    simpa only [sub_self, norm_zero, zero_mul] using (hw.sub_const w₀).norm.mul_const
      (δ⁻¹ * w₀.im⁻¹)
  have hh := hd.add (hμ.tendsto_cauchyTransform w₀ hw₀)
  simpa only [sub_add_cancel, zero_add] using hh

/-- A weakly convergent family with vanishing exact Pastur residual has a
limit solving the actual fixed-point equation throughout the upper half-plane. -/
theorem pastur_fixedPoint_of_weakly_of_residual
    {ι : Type*} {l : Filter ι} [NeBot l]
    (μn μ₀n : ι → ProbabilityMeasure ℝ) (μ μ₀ : ProbabilityMeasure ℝ)
    (hμ : Weakly l (fun n => (μn n : Measure ℝ)) μ)
    (hμ₀ : Weakly l (fun n => (μ₀n n : Measure ℝ)) μ₀)
    (s : ℝ) (hs : 0 ≤ s)
    (hres : ∀ z : ℂ, 0 < z.im → Tendsto
      (fun n => cauchyTransform (μn n) z -
        cauchyTransform (μ₀n n) (z - (s : ℂ) * cauchyTransform (μn n) z)) l (𝓝 0)) :
    ∀ z : ℂ, 0 < z.im → cauchyTransform μ z =
      cauchyTransform μ₀ (z - (s : ℂ) * cauchyTransform μ z) := by
  intro z hz
  have hm := hμ.tendsto_cauchyTransform z hz
  have hw : Tendsto (fun n => z - (s : ℂ) * cauchyTransform (μn n) z) l
      (𝓝 (z - (s : ℂ) * cauchyTransform μ z)) :=
    tendsto_const_nhds.sub (hm.const_mul (s : ℂ))
  have hwi : ∀ᶠ n in l, z.im ≤ (z - (s : ℂ) * cauchyTransform (μn n) z).im := by
    apply Eventually.of_forall
    intro n
    have hn := (im_cauchyTransform_neg (μn n) z hz).le
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    linarith [mul_nonpos_of_nonneg_of_nonpos hs hn]
  have hright := Weakly.tendsto_cauchyTransform_moving μ₀n μ₀ hμ₀
    (fun n => z - (s : ℂ) * cauchyTransform (μn n) z)
    (z - (s : ℂ) * cauchyTransform μ z) hw
    (pastur_shift_im_pos s hs hz (im_cauchyTransform_neg μ z hz).le) z.im hz hwi
  exact sub_eq_zero.mp (tendsto_nhds_unique (hm.sub hright) (hres z hz))

/-- Every cluster probability of a family with vanishing Pastur residual solves
the fixed-point equation. The cluster filter is explicitly nontrivial. -/
theorem pastur_fixedPoint_of_mapClusterPt_of_residual
    {ι : Type*} {l : Filter ι}
    (μn μ₀n : ι → ProbabilityMeasure ℝ) (μ μ₀ : ProbabilityMeasure ℝ)
    (hcluster : MapClusterPt μ l μn)
    (hμ₀ : Weakly l (fun n => (μ₀n n : Measure ℝ)) μ₀)
    (s : ℝ) (hs : 0 ≤ s)
    (hres : ∀ z : ℂ, 0 < z.im → Tendsto
      (fun n => cauchyTransform (μn n) z -
        cauchyTransform (μ₀n n) (z - (s : ℂ) * cauchyTransform (μn n) z)) l (𝓝 0)) :
    ∀ z : ℂ, 0 < z.im → cauchyTransform μ z =
      cauchyTransform μ₀ (z - (s : ℂ) * cauchyTransform μ z) := by
  let l' := comap μn (𝓝 μ) ⊓ l
  have : NeBot l' := Filter.neBot_inf_comap_iff_map'.mpr hcluster.neBot
  have ht : Tendsto μn l' (𝓝 μ) := tendsto_comap.mono_left inf_le_left
  have hw : Weakly l' (fun n => (μn n : Measure ℝ)) μ :=
    (weakly_iff_tendsto_probabilityMeasure l' μn μ).mpr ht
  exact pastur_fixedPoint_of_weakly_of_residual μn μ₀n μ μ₀ hw
    (fun f => (hμ₀ f).mono_left inf_le_right) s hs
    (fun z hz => (hres z hz).mono_left inf_le_right)

/-- Tightness and a vanishing pointwise Pastur residual imply convergence of the
whole family to a probability solving the exact Pastur equation. No support or
moment hypothesis is needed beyond the displayed tightness input. -/
theorem exists_weakly_pastur_of_tight_of_residual
    {ι : Type*} {l : Filter ι} [NeBot l]
    (μn μ₀n : ι → ProbabilityMeasure ℝ) (μ₀ : ProbabilityMeasure ℝ)
    (hμ₀ : Weakly l (fun n => (μ₀n n : Measure ℝ)) μ₀)
    (s : ℝ) (hs : 0 < s)
    (htight : IsTightMeasureSet (Set.range (fun n => (μn n : Measure ℝ))))
    (hres : ∀ z : ℂ, 0 < z.im → Tendsto
      (fun n => cauchyTransform (μn n) z -
        cauchyTransform (μ₀n n) (z - (s : ℂ) * cauchyTransform (μn n) z)) l (𝓝 0)) :
    ∃ μ : ProbabilityMeasure ℝ, Weakly l (fun n => (μn n : Measure ℝ)) μ ∧
      ∀ z : ℂ, 0 < z.im → cauchyTransform μ z =
        cauchyTransform μ₀ (z - (s : ℂ) * cauchyTransform μ z) := by
  have hcomp : IsCompact (closure (range μn)) :=
    isCompact_closure_of_isTightMeasureSet (by
      convert htight using 1
      ext ν
      constructor
      · rintro ⟨ξ, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨μn n, ⟨n, rfl⟩, rfl⟩)
  have hmem : ∀ᶠ n in l, μn n ∈ closure (range μn) :=
    Eventually.of_forall (fun n => subset_closure (mem_range_self n))
  obtain ⟨μ, _, hcluster⟩ := hcomp.exists_clusterPt
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hmem))
  have hfix := pastur_fixedPoint_of_mapClusterPt_of_residual μn μ₀n μ μ₀ hcluster hμ₀ s hs.le hres
  refine ⟨μ, ?_, hfix⟩
  apply (weakly_iff_tendsto_probabilityMeasure l μn μ).mpr
  apply hcomp.tendsto_nhds_of_unique_mapClusterPt hmem
  intro ν _ hν
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_cauchyTransform_eq_on_upperHalfPlane
  intro z hz
  have hfixν := pastur_fixedPoint_of_mapClusterPt_of_residual μn μ₀n ν μ₀ hν hμ₀ s hs.le hres
  exact pastur_fixedPoint_unique μ₀ s hs z (cauchyTransform ν z) (cauchyTransform μ z) hz
    (im_cauchyTransform_neg ν z hz).le (im_cauchyTransform_neg μ z hz).le (hfixν z hz) (hfix z hz)

/-- A uniform bound on the actual integrable second moments makes any family
of real probabilities tight. -/
theorem isTightMeasureSet_range_of_integral_sq_le
    {ι : Type*} (μ : ι → ProbabilityMeasure ℝ)
    (hi : ∀ i, Integrable (fun x : ℝ => x ^ 2) (μ i : Measure ℝ))
    (C : ℝ) (hC : ∀ i, (∫ x : ℝ, x ^ 2 ∂(μ i : Measure ℝ)) ≤ C) :
    IsTightMeasureSet (range (fun i => (μ i : Measure ℝ))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases hεtop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun _ _ => by simp [hεtop]⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  let R : ℝ := max 1 (C / ε.toReal)
  have hRone : 1 ≤ R := le_max_left _ _
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hRone
  have hCR : C ≤ ε.toReal * R := by
    have hh : C / ε.toReal ≤ R := le_max_right _ _
    have := (div_le_iff₀ hεr).mp hh
    linarith
  have hCRsq : C ≤ R ^ 2 * ε.toReal := by
    have hs : R ≤ R ^ 2 := by nlinarith
    exact hCR.trans (by nlinarith)
  refine ⟨closedBall (0 : ℝ) R, isCompact_closedBall _ _, ?_⟩
  rintro ν ⟨i, rfl⟩
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hεtop).mp
  have hsubset : (closedBall (0 : ℝ) R)ᶜ ⊆ {x : ℝ | R ^ 2 ≤ x ^ 2} := by
    intro x hx
    have hh : R < |x| := by simpa [mem_closedBall, Real.dist_eq, abs_of_nonneg hR.le] using hx
    exact le_of_lt ((sq_lt_sq₀ hR.le (abs_nonneg x)).mpr hh |>.trans_eq (sq_abs x))
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := (μ i : Measure ℝ)) (ae_of_all _ (fun x : ℝ => sq_nonneg x)) (hi i) (R ^ 2)
  have hm : R ^ 2 * (μ i : Measure ℝ).real (closedBall (0 : ℝ) R)ᶜ ≤ C := by
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) (sq_nonneg R)).trans
      (hmark.trans (hC i))
  exact le_of_mul_le_mul_left (hm.trans hCRsq) (sq_pos_of_pos hR)

/-- The canonical deformed-GUE mean eigenvalue laws are tight under the exact
uniform deterministic operator-norm-squared bound. All finite integrability is discharged. -/
theorem isTightMeasureSet_meanDeformedGUELaw
    (A : ∀ N : Size, OV.MatrixModel.Hermitian (N : ℕ)) (s : ℝ) (hs : 0 ≤ s)
    (R : ℝ) (hA : ∀ N, operatorNorm N (A N).val ^ 2 ≤ R) :
    IsTightMeasureSet (range (fun N => (meanDeformedGUELaw N s (A N) : Measure ℝ))) := by
  apply isTightMeasureSet_range_of_integral_sq_le (fun N => meanDeformedGUELaw N s (A N))
    (fun N => integrable_sq_meanDeformedGUELaw N s hs (A N)) (R + s)
  intro N
  have h := integral_sq_meanDeformedGUELaw_le N s hs (A N)
  linarith [hA N]

end HeatFlow
