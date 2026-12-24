/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FloorBatch2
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

private def row10 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 3, 3], 568, 27, 82589440, 743323392⟩
    128 [-64, 64, 77, 128] (by decide +kernel)

private def row11 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 3, 4], 22, 36, 4144, 1738800⟩
    8 [-6, 0, 5, 8] (by decide +kernel)

private def row12 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 3, 5], 9, 45, 41472, 414720⟩
    4 [-3, 0, 2, 3, 4] (by decide +kernel)

private def row13 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 3, 6], 9, 54, 4608, 564480⟩
    4 [-3, 0, 2, 3, 4] (by decide +kernel)

private def row14 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 3, 7], 8, 63, 56320, 580608⟩
    4 [-3, 0, 2, 3, 4] (by decide +kernel)

private def row15 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 3, 8], 22, 72, 181936, 5633712⟩
    4 [-3, 0, 2, 3, 4] (by decide +kernel)

private def row16 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 3, 9], 17, 81, 448000, 4147200⟩
    4 [-3, -2, 0, 2, 3, 4] (by decide +kernel)

private def row17 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 3, 10], 13, 90, 115072, 2927232⟩
    8 [-7, -4, 0, 4, 6, 8] (by decide +kernel)

private def row18 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 3, 11], 11, 99, 258048, 2488320⟩
    8 [-7, -4, 0, 4, 6, 8] (by decide +kernel)

private def row19 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 4], 17, 48, 29344, 1620000⟩
    16 [-15, -12, 0, 12, 16] (by decide +kernel)

private def row20 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 5], 19, 60, 4896, 2916000⟩
    8 [-7, -6, 0, 4, 6, 8] (by decide +kernel)

private def row21 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 6], 27, 72, 48024, 8026200⟩
    32 [-31, -16, 0, 16, 24, 32] (by decide +kernel)

def floorBatch2 : List CertifiedFloorRow := [
  row10, row11, row12, row13, row14, row15,
  row16, row17, row18, row19, row20, row21
]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
