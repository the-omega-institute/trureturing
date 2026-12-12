/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FloorBatch8
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-checked-floor-certificates)
   anchors: []
   utility: none
   digest: Checked strict return floors for a batch of shifted-order triples. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorRows

/-! Exact rational interval certificates for the replayed return floors. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def row37 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 22], 62, 264, 69331, 457413075⟩
    16 [-15, -12, -8, -4, 0, 4, 8, 12, 14, 16] (by decide +kernel)

private def row38 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 23], 19, 276, 78336, 46656000⟩
    32 [-31, -24, -16, -8, 0, 8, 16, 24, 28, 32] (by decide +kernel)

def floorBatch8 : List CertifiedFloorRow := [
  row37, row38
]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
