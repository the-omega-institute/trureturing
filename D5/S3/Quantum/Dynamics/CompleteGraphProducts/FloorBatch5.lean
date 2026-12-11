import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorRows

/-! Exact rational interval certificates for the replayed return floors. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def row35 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 20], 79, 240, 56800, 619164000⟩
    16 [-15, -14, -12, -8, 0, 4, 8, 12, 14, 16] (by decide +kernel)

private def row36 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 21], 19, 252, 65824, 39204000⟩
    16 [-15, -14, -12, -8, 0, 4, 8, 12, 14, 16] (by decide +kernel)

private def row37 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 22], 62, 264, 69331, 457413075⟩
    16 [-15, -14, -12, -8, -4, 0, 4, 8, 12, 14, 16] (by decide +kernel)

private def row38 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 23], 19, 276, 78336, 46656000⟩
    32 [-31, -30, -28, -24, -16, -8, 0, 8, 16, 24, 28, 32] (by decide +kernel)

private def row39 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 24], 53, 288, 86904, 394875000⟩
    32 [-31, -30, -28, -24, -16, -8, 0, 8, 16, 24, 28, 32] (by decide +kernel)

def floorBatch5 : List CertifiedFloorRow := [
  row35, row36, row37, row38, row39
]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
