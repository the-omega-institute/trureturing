/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode090/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code090 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode090/Rows000To002.holo_rows_code090
   digest: Exact holo_rows_code090 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code090Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code090_index000 :
    HoloNaturalRow directData (90 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 90 0 844 (sortPair 13 64) 1
  · change directData.holoMaps[90]!.pairNumbers[0]! = 844
    rw [holo_numbers_code090]
    decide
  · exact row_decode_of_list_query directData 844 (sortPair 13 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 64) 8 4 2 1 90
      masks013 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[90]!.signs[0]! = 1
    rw [holo_signs_code090]
    decide
  · exact Or.inl rfl

theorem holo_row_code090_index001 :
    HoloNaturalRow directData (90 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 90 1 1049 (sortPair 17 63) 1
  · change directData.holoMaps[90]!.pairNumbers[1]! = 1049
    rw [holo_numbers_code090]
    decide
  · exact row_decode_of_list_query directData 1049 (sortPair 17 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 63) 10 0 0 5 90
      masks017 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[90]!.signs[1]! = 1
    rw [holo_signs_code090]
    decide
  · exact Or.inl rfl

theorem holo_row_code090_index002 :
    HoloNaturalRow directData (90 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 90 2 1279 (sortPair 22 58) 1
  · change directData.holoMaps[90]!.pairNumbers[2]! = 1279
    rw [holo_numbers_code090]
    decide
  · exact row_decode_of_list_query directData 1279 (sortPair 22 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 58) 2 4 8 1 90
      masks022 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[90]!.signs[2]! = 1
    rw [holo_signs_code090]
    decide
  · exact Or.inl rfl

theorem holo_rows_code090 :
    ∀ i : Fin ((holoCoordinates directData).gram 90).dimension,
      HoloRowSound directData (90 : Fin 256) i := by
  apply holo_rows_of_natural directData 90 3 holo_dimension_code090
  intro j
  fin_cases j
  · exact holo_row_code090_index000
  · exact holo_row_code090_index001
  · exact holo_row_code090_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
