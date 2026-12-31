/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode159/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code159 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode159/Rows000To002.holo_rows_code159
   digest: Exact holo_rows_code159 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code159Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code159_index000 :
    HoloNaturalRow directData (159 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 159 0 435 (sortPair 6 54) 1
  · change directData.holoMaps[159]!.pairNumbers[0]! = 435
    rw [holo_numbers_code159]
    decide
  · exact row_decode_of_list_query directData 435 (sortPair 6 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 54) 12 8 3 1 159
      masks006 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[159]!.signs[0]! = 1
    rw [holo_signs_code159]
    decide
  · exact Or.inl rfl

theorem holo_row_code159_index001 :
    HoloNaturalRow directData (159 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 159 1 1086 (sortPair 18 51) 1
  · change directData.holoMaps[159]!.pairNumbers[1]! = 1086
    rw [holo_numbers_code159]
    decide
  · exact row_decode_of_list_query directData 1086 (sortPair 18 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 51) 10 8 5 1 159
      masks018 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[159]!.signs[1]! = 1
    rw [holo_signs_code159]
    decide
  · exact Or.inl rfl

theorem holo_row_code159_index002 :
    HoloNaturalRow directData (159 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 159 2 1179 (sortPair 20 49) 1
  · change directData.holoMaps[159]!.pairNumbers[2]! = 1179
    rw [holo_numbers_code159]
    decide
  · exact row_decode_of_list_query directData 1179 (sortPair 20 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 49) 6 0 9 9 159
      masks020 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[159]!.signs[2]! = 1
    rw [holo_signs_code159]
    decide
  · exact Or.inl rfl

theorem holo_rows_code159 :
    ∀ i : Fin ((holoCoordinates directData).gram 159).dimension,
      HoloRowSound directData (159 : Fin 256) i := by
  apply holo_rows_of_natural directData 159 3 holo_dimension_code159
  intro j
  fin_cases j
  · exact holo_row_code159_index000
  · exact holo_row_code159_index001
  · exact holo_row_code159_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
