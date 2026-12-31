/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode189/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code189 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode189/Rows000To002.holo_rows_code189
   digest: Exact holo_rows_code189 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code189Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code189_index000 :
    HoloNaturalRow directData (189 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 189 0 437 (sortPair 6 56) 1
  · change directData.holoMaps[189]!.pairNumbers[0]! = 437
    rw [holo_numbers_code189]
    decide
  · exact row_decode_of_list_query directData 437 (sortPair 6 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 56) 12 8 1 3 189
      masks006 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[189]!.signs[0]! = 1
    rw [holo_signs_code189]
    decide
  · exact Or.inl rfl

theorem holo_row_code189_index001 :
    HoloNaturalRow directData (189 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 189 1 1667 (sortPair 32 51) 1
  · change directData.holoMaps[189]!.pairNumbers[1]! = 1667
    rw [holo_numbers_code189]
    decide
  · exact row_decode_of_list_query directData 1667 (sortPair 32 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 51) 8 10 5 1 189
      masks032 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[189]!.signs[1]! = 1
    rw [holo_signs_code189]
    decide
  · exact Or.inl rfl

theorem holo_row_code189_index002 :
    HoloNaturalRow directData (189 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 189 2 1732 (sortPair 34 49) 1
  · change directData.holoMaps[189]!.pairNumbers[2]! = 1732
    rw [holo_numbers_code189]
    decide
  · exact row_decode_of_list_query directData 1732 (sortPair 34 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 49) 4 2 9 9 189
      masks034 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[189]!.signs[2]! = 1
    rw [holo_signs_code189]
    decide
  · exact Or.inl rfl

theorem holo_rows_code189 :
    ∀ i : Fin ((holoCoordinates directData).gram 189).dimension,
      HoloRowSound directData (189 : Fin 256) i := by
  apply holo_rows_of_natural directData 189 3 holo_dimension_code189
  intro j
  fin_cases j
  · exact holo_row_code189_index000
  · exact holo_row_code189_index001
  · exact holo_row_code189_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
