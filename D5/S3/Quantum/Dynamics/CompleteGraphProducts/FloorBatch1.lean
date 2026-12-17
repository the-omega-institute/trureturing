/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FloorBatch1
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

def pair23FloorRow : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 3], 9, 9, 1152, 11520⟩
    4 [0, 2, 3, 4] (by decide +kernel)

private def row0 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 2, 2], 6, 4, 3627, 25515⟩
    2 [-1, 2] (by decide +kernel)

private def row1 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 2, 3], 131, 18, 273280, 22239360⟩
    256 [-253, -252, -192, 64, 128, 256] (by decide +kernel)

private def row2 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 2, 4], 1010, 24, 172394875, 2065700475⟩
    512 [-384, 0, 310, 311, 512] (by decide +kernel)

private def row3 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 2, 5], 133, 10, 633888, 51578208⟩
    32 [-29, -28, -16, 32] (by decide +kernel)

private def row4 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 2, 6], 34, 36, 256131, 4584195⟩
    8 [-7, -4, 3, 4, 6, 8] (by decide +kernel)

private def row5 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 2, 7], 129, 42, 1059840, 86261760⟩
    128 [-127, -126, -96, 0, 64, 128] (by decide +kernel)

private def row6 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 2, 8], 11, 16, 28408, 787320⟩
    4 [-3, 0, 4] (by decide +kernel)

private def row7 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 2, 9], 39, 54, 144000, 12312000⟩
    32 [-31, -24, 0, 16, 24, 32] (by decide +kernel)

private def row8 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 2, 10], 19, 60, 120520, 3528360⟩
    8 [-7, -4, 2, 4, 6, 8] (by decide +kernel)

private def row9 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 2, 11], 27, 22, 93312, 8491392⟩
    8 [-7, 0, 8] (by decide +kernel)

def floorBatch1 : List CertifiedFloorRow := [
  row0, row1, row2, row3, row4, row5,
  row6, row7, row8, row9
]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
