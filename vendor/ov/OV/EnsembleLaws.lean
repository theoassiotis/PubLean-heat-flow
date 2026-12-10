module

public import OV.EnsembleDensities
public import OV.PositiveZeros

/-! # Normalized ensemble laws and their coherent infinite couplings

The source normalization and Dixon–Anderson identities are explicit inputs
for the exact row densities. This file proves the projective construction,
uniqueness, marginal identities, and almost-sure analytic convergence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace OV.Ensembles

/-- Precisely the two facts needed to normalize a nonzero finite measure. -/
structure FinitePositiveMass {S : Type*} [MeasurableSpace S] (μ : Measure S) : Prop where
  positive : 0 < μ univ
  finite : μ univ < ∞

noncomputable def normalize {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (h : FinitePositiveMass μ) : ProbabilityMeasure S :=
  ⟨(μ univ)⁻¹ • μ, ⟨ENNReal.inv_mul_cancel h.positive.ne' h.finite.ne⟩⟩

@[simp] theorem normalize_apply {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (h : FinitePositiveMass μ) (s : Set S) :
    (normalize μ h : Measure S) s = (μ univ)⁻¹ * μ s := by
  rfl

/-- The external finite-dimensional input: positive finite normalizers and
adjacent orbital consistency for specified, literal unnormalized measures.
It does not assume an infinite array, a boundary limit, or analytic convergence. -/
structure CoherentDensityFamily (θ : ℝ) (hθ : 0 < θ)
    (raw : (N : ℕ) → Measure (Tuple N)) where
  mass : ∀ N, FinitePositiveMass (raw N)
  consistent : Orbital.CoherentRows θ hθ (fun N => normalize (raw N) (mass N))

namespace CoherentDensityFamily

variable {θ : ℝ} {hθ : 0 < θ} {raw : (N : ℕ) → Measure (Tuple N)}

noncomputable def rows (D : CoherentDensityFamily θ hθ raw) (N : ℕ) :
    ProbabilityMeasure (Tuple N) := normalize (raw N) (D.mass N)

noncomputable def arrayLaw (D : CoherentDensityFamily θ hθ raw) :
    ProbabilityMeasure InterlacingArray := Orbital.infiniteArrayLaw D.consistent

theorem coherent (D : CoherentDensityFamily θ hθ raw) :
    Orbital.CoherentArrayLaw θ hθ D.arrayLaw := Orbital.infiniteArrayLaw_coherent D.consistent

theorem rowLaw (D : CoherentDensityFamily θ hθ raw) (N : ℕ) :
    Orbital.rowLaw D.arrayLaw N = D.rows N := Orbital.infiniteArrayLaw_rowLaw D.consistent N

theorem unique (D : CoherentDensityFamily θ hθ raw)
    (Q : ProbabilityMeasure InterlacingArray) (hQ : Orbital.CoherentArrayLaw θ hθ Q)
    (hrows : ∀ N, Orbital.rowLaw Q N = D.rows N) : Q = D.arrayLaw :=
  hQ.eq_infiniteArrayLaw D.consistent hrows

noncomputable def boundaryLaw (D : CoherentDensityFamily θ hθ raw)
    (B : Orbital.BoundaryTheorems θ hθ) : ProbabilityMeasure Parameters :=
  B.boundaryLaw D.arrayLaw D.coherent

/-- The ensemble's boundary law and its LP function law are fixed by the
finite-dimensional density and the Assiotis–Najnudel boundary hypotheses. -/
theorem convergence {β : ℝ} {hβ : 0 < β}
    {raw : (N : ℕ) → Measure (Tuple N)}
    (D : CoherentDensityFamily (β / 2) (div_pos hβ (by norm_num)) raw)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num))) :
    ∃ ω : InterlacingArray → Parameters, Measurable ω ∧
      D.arrayLaw.map ω = D.boundaryLaw B ∧
      ∀ᵐ a ∂(D.arrayLaw : Measure InterlacingArray),
        Conditions a.normalizedRows (ω a) ∧
        ∀ K : Set ℂ, IsCompact K →
          TendstoUniformlyOn
            (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
            (E (ω a)) atTop K := by
  obtain ⟨ω, hω, hlaw, hov⟩ := B.exists_boundary D.arrayLaw D.coherent
  refine ⟨ω, hω, hlaw, ?_⟩
  filter_upwards [hov, ae_scaled_characteristic_converges_on_compacts
    (D.arrayLaw : Measure InterlacingArray) id ω hov] with a ha hc
  refine ⟨ha, fun K hK => ?_⟩
  convert hc K hK using 1
  funext N z
  exact (a.scaledCharacteristic_eq N z).symm

theorem limitLaw {β : ℝ} {hβ : 0 < β}
    {raw : (N : ℕ) → Measure (Tuple N)}
    (D : CoherentDensityFamily (β / 2) (div_pos hβ (by norm_num)) raw)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num))) :
    ∃ F : InterlacingArray → LaguerrePolya, Measurable F ∧
      D.arrayLaw.map F = parameterLawPushforward (D.boundaryLaw B) ∧
      ∀ᵐ a ∂(D.arrayLaw : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
          ((F a).val : ℂ → ℂ) atTop K :=
  theorem_4_3_limitLaw β hβ B D.arrayLaw D.coherent

end CoherentDensityFamily

/-- Finite-dimensional Hua–Pickrell normalization and consistency, in the
target paper's parameter convention. At beta=2 these are AN Section 8's
literal formulas. At general beta the exponent parameters require a shift,
and the printed admissible ranges need not match the ranges of these weights. -/
abbrev HuaPickrellInput (β : ℝ) (hβ : 0 < β) (s : HPParameter) :=
  CoherentDensityFamily (β / 2) (div_pos hβ (by norm_num)) (hpUnnormalized β s.value)

/-- Finite-dimensional inverse-Laguerre normalization and consistency, with
exp(-2/x), the exact dimension shift, and eta>-1. -/
abbrev InverseLaguerreInput (β : ℝ) (hβ : 0 < β) (η : ILParameter) :=
  CoherentDensityFamily (β / 2) (div_pos hβ (by norm_num)) (ilUnnormalized β η.value)

end OV.Ensembles
