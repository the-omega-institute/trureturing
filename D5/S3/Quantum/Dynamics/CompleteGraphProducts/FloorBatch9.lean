/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FloorBatch9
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

private def row39 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 24], 53, 288, 86904, 394875000⟩
    32 [-31, -24, -16, -8, 0, 8, 16, 24, 28, 32] (by decide +kernel)

def floorBatch9 : List CertifiedFloorRow := [
  row39
]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
