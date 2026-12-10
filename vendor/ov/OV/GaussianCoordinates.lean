module

public import OV.GaussianGammaReduction

/-! # Product coordinates of finite complex Gaussian vectors -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Module WithLp Finset Set

namespace OV.MatrixModel

theorem map_pi_sigmaUncurry {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    (μ : (i : I) → J i → Measure ℝ) [∀ i j, IsProbabilityMeasure (μ i j)] :
    (Measure.pi (fun i => Measure.pi (μ i))).map
      (fun (x : (i : I) → J i → ℝ) (p : (i : I) × J i) => x p.1 p.2) =
        Measure.pi (fun p : (i : I) × J i => μ p.1 p.2) := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hm : Measurable (fun (x : (i : I) → J i → ℝ) (p : (i : I) × J i) => x p.1 p.2) :=
    measurable_sigmaUncurry
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun (x : (i : I) → J i → ℝ) (p : (i : I) × J i) => x p.1 p.2) ⁻¹'
      Set.univ.pi s = Set.univ.pi (fun i => Set.univ.pi (fun j => s ⟨i, j⟩)) := by
    ext x
    simp only [Set.mem_preimage, mem_univ_pi, Sigma.forall]
  rw [he, Measure.pi_pi]
  simp only [Measure.pi_pi, Fintype.prod_sigma]

theorem stdGaussian_complex_pi_finite (ι : Type*) [Fintype ι] :
    (Measure.pi (fun _ : ι => stdGaussian ℂ)).map (toLp 2) =
      stdGaussian (EuclideanSpace ℂ (ι)) := by
  classical
  let B := fun _ : ι => Complex.orthonormalBasisOneI
  let b := Pi.orthonormalBasis B
  let μ := Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)
  let f : (Fin 2 → ℝ) → ℂ := fun x => ∑ j, x j • Complex.orthonormalBasisOneI j
  have hf : Measurable f := by fun_prop
  have hscalar : μ.map f = stdGaussian ℂ :=
    (stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI).symm
  have hp := Measure.pi_map_pi (μ := fun _ : ι => μ) (f := fun _ => f)
    (fun _ : ι => hf.aemeasurable)
  change (Measure.pi (fun _ : ι => μ)).map (fun x i => f (x i)) =
    Measure.pi (fun _ : ι => μ.map f) at hp
  rw [hscalar] at hp
  have hmf : Measurable (fun x : ι → Fin 2 → ℝ => fun i => f (x i)) :=
    Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
  have hmu : Measurable (fun (x : ι → Fin 2 → ℝ) (p : (i : ι) × Fin 2) => x p.1 p.2) :=
    measurable_sigmaUncurry
  rw [← hp, Measure.map_map (PiLp.continuous_toLp 2 _).measurable hmf,
    stdGaussian_eq_map_pi_orthonormalBasis b,
    ← map_pi_sigmaUncurry (fun (_ : ι) (_ : Fin 2) => gaussianReal 0 1),
    Measure.map_map (by fun_prop) hmu]
  congr 1
  funext x
  apply (WithLp.equiv 2 (ι → ℂ)).injective
  funext i
  change f (x i) = (∑ p : (j : ι) × Fin 2, x p.1 p.2 • b p) i
  simp [b, B, Pi.orthonormalBasis_apply, Pi.single_apply, Fintype.sum_sigma, f,
    Finset.sum_add_distrib]

theorem stdGaussian_complex_pi (N : ℕ) :
    (Measure.pi (fun _ : Fin N => stdGaussian ℂ)).map (toLp 2) =
      stdGaussian (EuclideanSpace ℂ (Fin N)) := stdGaussian_complex_pi_finite (Fin N)

/-- Independence upgrades the scalar radial identity to the full Gamma vector
identity used by the Haar-row reduction. -/
theorem gaussianSquaredGamma_of_scalar
    (h : (stdGaussian ℂ).map (fun z : ℂ => ‖z‖ ^ 2 / 2) = gammaMeasure 1 1) :
    GaussianSquaredGamma := by
  intro N
  rw [← stdGaussian_complex_pi (N + 1),
    Measure.map_map (measurable_halfSquaredCoordinates _) (PiLp.continuous_toLp 2 _).measurable]
  have hm : Measurable (fun z : ℂ => ‖z‖ ^ 2 / 2) := continuous_norm.pow 2 |>.div_const 2 |>.measurable
  have he := Measure.pi_map_pi (μ := fun _ : Fin (N + 1) => stdGaussian ℂ)
    (f := fun _ (z : ℂ) => ‖z‖ ^ 2 / 2) (fun _ => hm.aemeasurable)
  rw [h] at he
  exact he

end OV.MatrixModel
