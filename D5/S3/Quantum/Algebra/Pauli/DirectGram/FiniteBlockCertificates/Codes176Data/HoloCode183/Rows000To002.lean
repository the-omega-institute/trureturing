/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode183/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code183 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode183/Rows000To002.holo_rows_code183
   digest: Exact holo_rows_code183 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code183Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code183_index000 :
    HoloNaturalRow directData (183 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 183 0 496 (sortPair 7 55) 1
  · change directData.holoMaps[183]!.pairNumbers[0]! = 496
    rw [holo_numbers_code183]
    decide
  · exact row_decode_of_list_query directData 496 (sortPair 7 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 55) 4 8 3 3 183
      masks007 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[183]!.signs[0]! = 1
    rw [holo_signs_code183]
    decide
  · exact Or.inl rfl

theorem holo_row_code183_index001 :
    HoloNaturalRow directData (183 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 183 1 1442 (sortPair 26 51) 1
  · change directData.holoMaps[183]!.pairNumbers[1]! = 1442
    rw [holo_numbers_code183]
    decide
  · exact row_decode_of_list_query directData 1442 (sortPair 26 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 51) 2 10 5 1 183
      masks026 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[183]!.signs[1]! = 1
    rw [holo_signs_code183]
    decide
  · exact Or.inl rfl

theorem holo_row_code183_index002 :
    HoloNaturalRow directData (183 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 183 2 1481 (sortPair 27 50) 1
  · change directData.holoMaps[183]!.pairNumbers[2]! = 1481
    rw [holo_numbers_code183]
    decide
  · exact row_decode_of_list_query directData 1481 (sortPair 27 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 50) 6 2 1 9 183
      masks027 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[183]!.signs[2]! = 1
    rw [holo_signs_code183]
    decide
  · exact Or.inl rfl

theorem holo_rows_code183 :
    ∀ i : Fin ((holoCoordinates directData).gram 183).dimension,
      HoloRowSound directData (183 : Fin 256) i := by
  apply holo_rows_of_natural directData 183 3 holo_dimension_code183
  intro j
  fin_cases j
  · exact holo_row_code183_index000
  · exact holo_row_code183_index001
  · exact holo_row_code183_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
