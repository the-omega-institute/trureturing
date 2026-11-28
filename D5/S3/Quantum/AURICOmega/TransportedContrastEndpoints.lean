/- GID: D5/S3/Quantum/AURICOmega/TransportedContrastEndpoints
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/TransportedContrastEndpoints
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Characterize positivity on two reflected differences. -/

import Mathlib.Algebra.Order.Field.Rat
import OmegaMath.Geometry.TransportedContrastEndpoints

namespace D5.S3.Quantum.AURICOmega.TransportedContrastEndpoints

open scoped Matrix

/-- A rational normalized reflected table is nonnegative on the two differences exactly
when its two deficits are nonnegative and their product bounds the squared contrast. -/
theorem reflected_balanced_nonneg_iff (G : Matrix (Fin 4) (Fin 4) ℚ)
    (hdiag : ∀ i, G i i = 1) (hsym : G.IsSymm)
    (h03 : G 0 3 = G 1 2) (h13 : G 1 3 = G 0 2) :
    (∀ u v : ℚ, let c := ![u, -u, v, -v]
      0 ≤ ∑ i, ∑ j, c i * c j * G i j) ↔
    0 ≤ 1 - G 0 1 ∧ 0 ≤ 1 - G 2 3 ∧
      (G 0 2 - G 1 2) ^ 2 ≤ (1 - G 0 1) * (1 - G 2 3) :=
  Omega.Geometry.TransportedContrastEndpoints.reflected_balanced_nonneg_iff G hdiag hsym h03 h13

end D5.S3.Quantum.AURICOmega.TransportedContrastEndpoints
