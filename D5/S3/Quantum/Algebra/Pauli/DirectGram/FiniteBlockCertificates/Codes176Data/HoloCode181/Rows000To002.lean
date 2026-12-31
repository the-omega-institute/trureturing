/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode181/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code181 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode181/Rows000To002.holo_rows_code181
   digest: Exact holo_rows_code181 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code181Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code181_index000 :
    HoloNaturalRow directData (181 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 181 0 497 (sortPair 7 56) 1
  · change directData.holoMaps[181]!.pairNumbers[0]! = 497
    rw [holo_numbers_code181]
    decide
  · exact row_decode_of_list_query directData 497 (sortPair 7 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 56) 4 8 1 3 181
      masks007 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[181]!.signs[0]! = 1
    rw [holo_signs_code181]
    decide
  · exact Or.inl rfl

theorem holo_row_code181_index001 :
    HoloNaturalRow directData (181 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 181 1 1701 (sortPair 33 51) 1
  · change directData.holoMaps[181]!.pairNumbers[1]! = 1701
    rw [holo_numbers_code181]
    decide
  · exact row_decode_of_list_query directData 1701 (sortPair 33 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 51) 0 10 5 1 181
      masks033 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[181]!.signs[1]! = 1
    rw [holo_signs_code181]
    decide
  · exact Or.inl rfl

theorem holo_row_code181_index002 :
    HoloNaturalRow directData (181 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 181 2 1733 (sortPair 34 50) 1
  · change directData.holoMaps[181]!.pairNumbers[2]! = 1733
    rw [holo_numbers_code181]
    decide
  · exact row_decode_of_list_query directData 1733 (sortPair 34 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 50) 4 2 1 9 181
      masks034 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[181]!.signs[2]! = 1
    rw [holo_signs_code181]
    decide
  · exact Or.inl rfl

theorem holo_rows_code181 :
    ∀ i : Fin ((holoCoordinates directData).gram 181).dimension,
      HoloRowSound directData (181 : Fin 256) i := by
  apply holo_rows_of_natural directData 181 3 holo_dimension_code181
  intro j
  fin_cases j
  · exact holo_row_code181_index000
  · exact holo_row_code181_index001
  · exact holo_row_code181_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
