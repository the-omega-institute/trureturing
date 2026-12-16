/- GID: D5/S3/Combinatorics/Graph/StarForming/HeawoodIncidence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarForming/HeawoodIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Binary incidence pairing for Heawood graphs. -/

import OmegaMath.Combinatorics.StarForming

/-! The binary incidence pairing from subquorum-colorings
48728b42d39ab3de5de251c61da5a404ec418a69, Apache-2.0. -/

namespace D5.S3.Combinatorics.Graph.StarForming.HeawoodCertificates

def dot (first second : Nat) : Nat :=
  Omega.StarForming.heawoodDot first second

example (first second : Nat) : dot first second =
  Omega.Nat.mod (Omega.Nat.mod first 2 * Omega.Nat.mod second 2 +
    Omega.Nat.mod (Omega.Nat.div first 2) 2 * Omega.Nat.mod (Omega.Nat.div second 2) 2 +
    Omega.Nat.div first 4 * Omega.Nat.div second 4) 2 := rfl

end D5.S3.Combinatorics.Graph.StarForming.HeawoodCertificates
