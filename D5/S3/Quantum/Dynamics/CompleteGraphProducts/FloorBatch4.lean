import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorRows

/-! Exact rational interval certificates for the replayed return floors. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def row29 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 14], 282, 168, 28899, 4025851875⟩
    16 [-15, -14, -12, -8, 0, 8, 12, 14, 16] (by decide +kernel)

private def row30 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 15], 19, 180, 34816, 20736000⟩
    16 [-15, -14, -12, -8, 0, 8, 12, 14, 16] (by decide +kernel)

private def row31 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 16], 319, 192, 36736, 6616944000⟩
    16 [-15, -14, -12, -8, 0, 8, 12, 14, 16] (by decide +kernel)

private def row32 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 17], 19, 204, 44064, 26244000⟩
    16 [-15, -14, -12, -8, 0, 8, 12, 14, 16] (by decide +kernel)

private def row33 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 18], 119, 216, 46224, 1150146000⟩
    16 [-15, -14, -12, -8, 0, 8, 12, 14, 16] (by decide +kernel)

private def row34 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 19], 19, 228, 54400, 32400000⟩
    16 [-15, -14, -12, -8, 0, 4, 8, 12, 14, 16] (by decide +kernel)

def floorBatch4 : List CertifiedFloorRow := [
  row29, row30, row31, row32, row33, row34
]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
