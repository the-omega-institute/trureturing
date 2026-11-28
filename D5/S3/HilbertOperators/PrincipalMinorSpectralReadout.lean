/- GID: D5/S3/HilbertOperators/PrincipalMinorSpectralReadout
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/PrincipalMinorSpectralReadout
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A principal minor gives an eigenvector coordinate at a simple eigenvalue. -/

import OmegaMath.Analysis.PrincipalMinorSpectralReadout

/-! The simple-eigenvalue readout of the deleted boundary coordinate. -/

open Matrix Polynomial

namespace D5.S3.HilbertOperators.PrincipalMinorSpectralReadout

/-- Read one eigenvector coordinate through its deleted principal minor. -/
theorem charpoly_delete_eval_at_simple_eigenvalue {n : ℕ}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hH : H.IsHermitian)
    (k i : Fin (n + 1)) (hSimple : ∀ j ≠ k, hH.eigenvalues j ≠ hH.eigenvalues k) :
    let x : ℂ := hH.eigenvalues k
    let u := hH.eigenvectorBasis k
    H.charpoly.derivative.eval x ≠ 0 ∧
      (H.submatrix i.succAbove i.succAbove).charpoly.eval x =
        H.charpoly.derivative.eval x * (star (⇑u i) * ⇑u i) :=
  Omega.Analysis.PrincipalMinorSpectralReadout.charpoly_delete_eval_at_simple_eigenvalue
    hH k i hSimple

end D5.S3.HilbertOperators.PrincipalMinorSpectralReadout
