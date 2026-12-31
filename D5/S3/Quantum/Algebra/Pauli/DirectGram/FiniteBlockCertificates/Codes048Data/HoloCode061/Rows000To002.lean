/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode061/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code061 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode061/Rows000To002.holo_rows_code061
   digest: Exact holo_rows_code061 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code061Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code061_index000 :
    HoloNaturalRow directData (61 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 61 0 376 (sortPair 5 56) 1
  · change directData.holoMaps[61]!.pairNumbers[0]! = 376
    rw [holo_numbers_code061]
    decide
  · exact row_decode_of_list_query directData 376 (sortPair 5 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 56) 12 0 1 3 61
      masks005 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[61]!.signs[0]! = 1
    rw [holo_signs_code061]
    decide
  · exact Or.inl rfl

theorem holo_row_code061_index001 :
    HoloNaturalRow directData (61 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 61 1 1632 (sortPair 31 51) 1
  · change directData.holoMaps[61]!.pairNumbers[1]! = 1632
    rw [holo_numbers_code061]
    decide
  · exact row_decode_of_list_query directData 1632 (sortPair 31 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 51) 8 2 5 1 61
      masks031 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[61]!.signs[1]! = 1
    rw [holo_signs_code061]
    decide
  · exact Or.inl rfl

theorem holo_row_code061_index002 :
    HoloNaturalRow directData (61 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 61 2 1731 (sortPair 34 48) 1
  · change directData.holoMaps[61]!.pairNumbers[2]! = 1731
    rw [holo_numbers_code061]
    decide
  · exact row_decode_of_list_query directData 1731 (sortPair 34 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 48) 4 2 9 1 61
      masks034 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[61]!.signs[2]! = 1
    rw [holo_signs_code061]
    decide
  · exact Or.inl rfl

theorem holo_rows_code061 :
    ∀ i : Fin ((holoCoordinates directData).gram 61).dimension,
      HoloRowSound directData (61 : Fin 256) i := by
  apply holo_rows_of_natural directData 61 3 holo_dimension_code061
  intro j
  fin_cases j
  · exact holo_row_code061_index000
  · exact holo_row_code061_index001
  · exact holo_row_code061_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
