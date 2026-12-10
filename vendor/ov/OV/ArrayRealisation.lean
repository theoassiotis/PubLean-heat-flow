module

public import OV.Theorem43

/-!
# Uniqueness of coherent realisation of a random LP law

The array assertion of Proposition 4.8, in the stronger form valid for every
LP law, without restricting its zeros to an Airy point-process distribution.
The Assiotis–Najnudel boundary input remains explicit.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace OV

/-- A law on arrays realises rho as its almost-sure locally uniform polynomial limit. -/
def RealisesLP (M : ProbabilityMeasure InterlacingArray) (ρ : ProbabilityMeasure LaguerrePolya) : Prop :=
  ∃ F : InterlacingArray → LaguerrePolya, Measurable F ∧ M.map F = ρ ∧
    ∀ᵐ a ∂(M : Measure InterlacingArray), ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn
        (fun N z => ∏ i : Fin N, (1 - z * ((a.row N).x i : ℂ) / (N : ℂ)))
        ((F a).val : ℂ → ℂ) atTop K

/-- A locally uniform polynomial limit has only one possible LP-valued law. -/
theorem realisesLP_law_unique {M : ProbabilityMeasure InterlacingArray}
    {ρ σ : ProbabilityMeasure LaguerrePolya} (hρ : RealisesLP M ρ) (hσ : RealisesLP M σ) : ρ = σ := by
  obtain ⟨F, _, hF, hcF⟩ := hρ
  obtain ⟨G, _, hG, hcG⟩ := hσ
  have he : F =ᵐ[(M : Measure InterlacingArray)] G := by
    filter_upwards [hcF, hcG] with a ha hb
    apply Subtype.ext
    ext z
    exact tendsto_nhds_unique
      ((ha {z} isCompact_singleton).tendsto_at (mem_singleton z))
      ((hb {z} isCompact_singleton).tendsto_at (mem_singleton z))
  rw [← hF, ← hG]
  apply Subtype.ext
  exact Measure.map_congr he

/-- Coherent laws are classified by the laws of their LP limits. -/
noncomputable def coherentLawEquivLP {θ : ℝ} {hθ : 0 < θ}
    (B : Orbital.BoundaryTheorems θ hθ) :
    {M : ProbabilityMeasure InterlacingArray // Orbital.CoherentArrayLaw θ hθ M} ≃
      ProbabilityMeasure LaguerrePolya := B.lawEquiv.symm.trans parameterLawEquivLP

theorem realisesLP_boundaryLaw (β : ℝ) (hβ : 0 < β)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num)))
    (M : ProbabilityMeasure InterlacingArray)
    (hc : Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M) :
    RealisesLP M (parameterLawPushforward (B.boundaryLaw M hc)) :=
  theorem_4_3_limitLaw β hβ B M hc

/-- **Proposition 4.8, array assertion**: every LP law, hence in particular every
law with Airy zeros, has a unique coherent realisation at each fixed beta>0. -/
theorem proposition_4_8_array (β : ℝ) (hβ : 0 < β)
    (B : Orbital.BoundaryTheorems (β / 2) (div_pos hβ (by norm_num)))
    (ρ : ProbabilityMeasure LaguerrePolya) :
    ∃! M : ProbabilityMeasure InterlacingArray,
      Orbital.CoherentArrayLaw (β / 2) (div_pos hβ (by norm_num)) M ∧ RealisesLP M ρ := by
  obtain ⟨M, hc, hF⟩ := theorem_4_3_realisation β hβ B ρ
  refine ⟨M, ⟨hc, hF⟩, ?_⟩
  intro Q hQ
  have hMlaw := realisesLP_law_unique hF (realisesLP_boundaryLaw β hβ B M hc)
  have hQlaw := realisesLP_law_unique hQ.2 (realisesLP_boundaryLaw β hβ B Q hQ.1)
  have he : coherentLawEquivLP B ⟨Q, hQ.1⟩ = coherentLawEquivLP B ⟨M, hc⟩ := by
    exact hQlaw.symm.trans hMlaw
  exact congrArg Subtype.val ((coherentLawEquivLP B).injective he)

end OV
