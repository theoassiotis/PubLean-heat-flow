module

public import HeatFlow.Definitions
public import OV.HermitianSpaces

/-!
Fixed-size Hermitian spectral factorisation from the bundled `OV` library.
-/


@[expose] public section

noncomputable section

namespace HeatFlow.ReuseEvidence

/-- Consume the random-entire Hermitian factorisation at HeatFlow's positive-size
matrix type. The roots remain explicitly real-valued, then coerce to `ℂ`.
This proves only finite-N Hermitian spectral factorisation. -/
theorem hermitian_charpoly_factor {N : HeatFlow.Size} (A : HeatFlow.Mat N)
    (hA : A.IsHermitian) :
    A.charpoly = ∏ i : Fin (N : ℕ),
      (Polynomial.X - Polynomial.C
        (((OV.MatrixModel.eigenvalues
          (⟨A, hA⟩ : OV.MatrixModel.Hermitian (N : ℕ))).x i : ℝ) : ℂ)) := by
  exact OV.MatrixModel.charpoly_eq ⟨A, hA⟩

end HeatFlow.ReuseEvidence
