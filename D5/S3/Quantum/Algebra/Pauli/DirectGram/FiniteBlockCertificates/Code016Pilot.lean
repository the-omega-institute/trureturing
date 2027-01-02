/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Code016Pilot
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code016 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Code016Pilot.holo_rows_code016
   digest: Exact holo_rows_code016 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.HoloCode016.Rows000To019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.MixedCode016.Rows000To039

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code016 :
    directData.holoMaps[16]!.representative < 5 ∧
    directData.holoMaps[16]!.signs.size =
      directData.holoMaps[16]!.pairNumbers.size ∧
    directData.holoMaps[16]!.pairNumbers.size =
      ((holoCoordinates directData).gram 16).dimension := by
  exact Codes016Data.holo_shape_code016

theorem holo_rows_code016 :
    ∀ i : Fin ((holoCoordinates directData).gram 16).dimension,
      HoloRowSound directData (16 : Fin 256) i := by
  exact Codes016Data.holo_rows_code016

theorem mixed_map_shape_code016 :
    directData.mixedMaps[16]!.representative < 5 ∧
    directData.mixedMaps[16]!.signs.size =
      directData.mixedMaps[16]!.pairNumbers.size ∧
    directData.mixedMaps[16]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 16).dimension := by
  exact Codes016Data.mixed_shape_code016

theorem mixed_rows_code016 :
    ∀ i : Fin ((mixedCoordinates directData).gram 16).dimension,
      MixedRowSound directData (16 : Fin 256) i := by
  exact Codes016Data.mixed_rows_code016

end PauliDirectGramDraft.FiniteBlockCertificates
