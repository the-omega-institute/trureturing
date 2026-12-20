/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FloorBatch7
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

private def row51 : CertifiedFloorRow :=
  certifyFloorRow ⟨[3, 3, 3], 11, 9, 3648, 491520⟩
    1 [0, 1] (by decide +kernel)

private def row52 : CertifiedFloorRow :=
  certifyFloorRow ⟨[3, 3, 4], 14, 48, 445184, 1248000⟩
    4 [-3, -2, 0, 3, 4] (by decide +kernel)

private def row53 : CertifiedFloorRow :=
  certifyFloorRow ⟨[3, 3, 5], 9, 30, 322560, 737280⟩
    2 [-1, 0, 1, 2] (by decide +kernel)

private def row54 : CertifiedFloorRow :=
  certifyFloorRow ⟨[3, 3, 6], 10, 72, 627456, 1241856⟩
    4 [-3, -2, 0, 2, 3, 4] (by decide +kernel)

private def row55 : CertifiedFloorRow :=
  certifyFloorRow ⟨[3, 3, 7], 6, 21, 20480, 573440⟩
    2 [-1, 0, 2] (by decide +kernel)

private def row56 : CertifiedFloorRow :=
  certifyFloorRow ⟨[3, 3, 8], 9, 96, 995328, 1658880⟩
    4 [-3, -2, 0, 2, 3, 4] (by decide +kernel)

private def row57 : CertifiedFloorRow :=
  certifyFloorRow ⟨[3, 3, 9], 8, 54, 1022976, 1612800⟩
    4 [-3, 0, 3, 4] (by decide +kernel)

private def row58 : CertifiedFloorRow :=
  certifyFloorRow ⟨[3, 3, 10], 8, 120, 1296128, 1951488⟩
    8 [-7, -6, -4, 0, 4, 6, 7, 8] (by decide +kernel)

private def row59 : CertifiedFloorRow :=
  certifyFloorRow ⟨[3, 4, 4], 11, 64, 84864, 1200000⟩
    4 [-3, -2, 0, 3, 4] (by decide +kernel)

private def row60 : CertifiedFloorRow :=
  certifyFloorRow ⟨[3, 4, 5], 8, 80, 317376, 907200⟩
    4 [-3, -2, 0, 2, 3, 4] (by decide +kernel)

private def row61 : CertifiedFloorRow :=
  certifyFloorRow ⟨[4, 4, 4], 53, 16, 9656, 43875000⟩
    2 [-1, 0, 2] (by decide +kernel)

def floorBatch7 : List CertifiedFloorRow := [
  row51, row52, row53, row54, row55, row56,
  row57, row58, row59, row60, row61
]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
