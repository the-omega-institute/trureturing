/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FloorBatch5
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

private def row35 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 20], 79, 240, 56800, 619164000⟩
    16 [-15, -14, -8, 0, 4, 8, 12, 14, 16] (by decide +kernel)

private def row36 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 21], 19, 252, 65824, 39204000⟩
    16 [-15, -12, -8, 0, 4, 8, 12, 14, 16] (by decide +kernel)

def floorBatch5 : List CertifiedFloorRow := [
  row35, row36
]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
