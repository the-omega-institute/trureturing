/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode191/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code191 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode191/Rows000To002.holo_rows_code191
   digest: Exact holo_rows_code191 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code191Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code191_index000 :
    HoloNaturalRow directData (191 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 191 0 436 (sortPair 6 55) 1
  · change directData.holoMaps[191]!.pairNumbers[0]! = 436
    rw [holo_numbers_code191]
    decide
  · exact row_decode_of_list_query directData 436 (sortPair 6 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 55) 12 8 3 3 191
      masks006 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[191]!.signs[0]! = 1
    rw [holo_signs_code191]
    decide
  · exact Or.inl rfl

theorem holo_row_code191_index001 :
    HoloNaturalRow directData (191 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 191 1 1401 (sortPair 25 51) 1
  · change directData.holoMaps[191]!.pairNumbers[1]! = 1401
    rw [holo_numbers_code191]
    decide
  · exact row_decode_of_list_query directData 1401 (sortPair 25 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 51) 10 10 5 1 191
      masks025 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[191]!.signs[1]! = 1
    rw [holo_signs_code191]
    decide
  · exact Or.inl rfl

theorem holo_row_code191_index002 :
    HoloNaturalRow directData (191 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 191 2 1480 (sortPair 27 49) 1
  · change directData.holoMaps[191]!.pairNumbers[2]! = 1480
    rw [holo_numbers_code191]
    decide
  · exact row_decode_of_list_query directData 1480 (sortPair 27 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 49) 6 2 9 9 191
      masks027 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[191]!.signs[2]! = 1
    rw [holo_signs_code191]
    decide
  · exact Or.inl rfl

theorem holo_rows_code191 :
    ∀ i : Fin ((holoCoordinates directData).gram 191).dimension,
      HoloRowSound directData (191 : Fin 256) i := by
  apply holo_rows_of_natural directData 191 3 holo_dimension_code191
  intro j
  fin_cases j
  · exact holo_row_code191_index000
  · exact holo_row_code191_index001
  · exact holo_row_code191_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
