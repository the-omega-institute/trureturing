import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorRows

/-! Exact rational interval certificates for the replayed return floors. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def row22 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 7], 19, 84, 8704, 5184000⟩
    8 [-7, -6, -4, 0, 4, 6, 8] (by decide +kernel)

private def row23 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 8], 38, 96, 52531, 26298675⟩
    64 [-63, -62, -60, -56, -48, -32, 0, 32, 48, 64] (by decide +kernel)

private def row24 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 9], 19, 108, 13600, 8100000⟩
    8 [-7, -6, -4, 0, 4, 6, 8] (by decide +kernel)

private def row25 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 10], 57, 120, 54000, 88426800⟩
    64 [-63, -62, -60, -56, -48, -32, 0, 32, 48, 64] (by decide +kernel)

private def row26 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 11], 19, 132, 19584, 11664000⟩
    16 [-15, -14, -12, -8, 0, 8, 12, 14, 16] (by decide +kernel)

private def row27 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 12], 89, 144, 33264, 301158000⟩
    64 [-63, -62, -60, -56, -48, -32, 0, 32, 48, 56, 64] (by decide +kernel)

private def row28 : CertifiedFloorRow :=
  certifyFloorRow ⟨[2, 4, 13], 19, 156, 26656, 15876000⟩
    16 [-15, -14, -12, -8, 0, 8, 12, 14, 16] (by decide +kernel)

def floorBatch3 : List CertifiedFloorRow := [
  row22, row23, row24, row25, row26, row27,
  row28
]

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
