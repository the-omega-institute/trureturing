/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FloorBatch6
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

private def row40 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 5, 5], 4, 25, 9072, 174960⟩
    2 [-1, 0, 2] (by decide +kernel)

private def row41 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 5, 6], 9, 90, 10368, 1270080⟩
    8 [-7, -4, 0, 4, 6, 8] (by decide +kernel)

private def row42 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 5, 7], 7, 105, 92160, 995328⟩
    8 [-7, -4, 0, 4, 6, 8] (by decide +kernel)

private def row43 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 5, 8], 7, 40, 17856, 1259712⟩
    4 [-3, -2, 2, 4] (by decide +kernel)

private def row44 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 5, 9], 6, 135, 97200, 1134000⟩
    8 [-7, -4, 0, 4, 7, 8] (by decide +kernel)

private def row45 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 5, 10], 6, 150, 24300, 1372140⟩
    8 [-7, -4, 0, 4, 7, 8] (by decide +kernel)

private def row46 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 5, 11], 5, 55, 82944, 1119744⟩
    4 [-3, 0, 2, 4] (by decide +kernel)

private def row47 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 6, 6], 66, 108, 17595, 94107195⟩
    64 [-63, -60, -32, 0, 32, 48, 64] (by decide +kernel)

private def row48 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 6, 7], 9, 126, 18432, 2257920⟩
    8 [-7, -4, 0, 4, 7, 8] (by decide +kernel)

private def row49 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 6, 8], 79, 144, 20448, 222899040⟩
    16 [-15, -14, -8, 0, 8, 14, 16] (by decide +kernel)

private def row50 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 7, 7], 12, 147, 552960, 5271552⟩
    8 [-7, -4, 0, 4, 7, 8] (by decide +kernel)

def floorBatch6 : List CertifiedFloorRow := [
  row40, row41, row42, row43, row44, row45,
  row46, row47, row48, row49, row50
]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
