import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.HoloCode000.Rows040To066
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.MixedCode000.Rows040To066

/-! Full code000 closure only; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Code000All

open Quartic Quartic.Generated DirectBlockAssembly

theorem holo_shape :
    directData.holoMaps[0]!.representative < 5 ∧
      directData.holoMaps[0]!.signs.size = directData.holoMaps[0]!.pairNumbers.size ∧
      directData.holoMaps[0]!.pairNumbers.size = ((holoCoordinates directData).gram 0).dimension :=
  Codes000Data.holo_shape_code000

theorem holo_rows :
    ∀ i : Fin ((holoCoordinates directData).gram 0).dimension,
      HoloRowSound directData (0 : Fin 256) i :=
  Codes000Data.holo_rows_code000

theorem mixed_shape :
    directData.mixedMaps[0]!.representative < 5 ∧
      directData.mixedMaps[0]!.signs.size = directData.mixedMaps[0]!.pairNumbers.size ∧
      directData.mixedMaps[0]!.pairNumbers.size = ((mixedCoordinates directData).gram 0).dimension :=
  Codes000Data.mixed_shape_code000

theorem mixed_rows :
    ∀ i : Fin ((mixedCoordinates directData).gram 0).dimension,
      MixedRowSound directData (0 : Fin 256) i :=
  Codes000Data.mixed_rows_code000

end PauliDirectGramDraft.FiniteBlockCertificates.Code000All
