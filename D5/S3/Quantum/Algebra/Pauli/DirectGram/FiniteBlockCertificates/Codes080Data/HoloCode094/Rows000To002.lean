/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode094/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code094 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode094/Rows000To002.holo_rows_code094
   digest: Exact holo_rows_code094 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code094Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code094_index000 :
    HoloNaturalRow directData (94 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 94 0 622 (sortPair 9 64) 1
  · change directData.holoMaps[94]!.pairNumbers[0]! = 622
    rw [holo_numbers_code094]
    decide
  · exact row_decode_of_list_query directData 622 (sortPair 9 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 64) 12 4 2 1 94
      masks009 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[94]!.signs[0]! = 1
    rw [holo_signs_code094]
    decide
  · exact Or.inl rfl

theorem holo_row_code094_index001 :
    HoloNaturalRow directData (94 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 94 1 1048 (sortPair 17 62) 1
  · change directData.holoMaps[94]!.pairNumbers[1]! = 1048
    rw [holo_numbers_code094]
    decide
  · exact row_decode_of_list_query directData 1048 (sortPair 17 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 62) 10 0 4 5 94
      masks017 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[94]!.signs[1]! = 1
    rw [holo_signs_code094]
    decide
  · exact Or.inl rfl

theorem holo_row_code094_index002 :
    HoloNaturalRow directData (94 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 94 2 1234 (sortPair 21 58) 1
  · change directData.holoMaps[94]!.pairNumbers[2]! = 1234
    rw [holo_numbers_code094]
    decide
  · exact row_decode_of_list_query directData 1234 (sortPair 21 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 58) 6 4 8 1 94
      masks021 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[94]!.signs[2]! = 1
    rw [holo_signs_code094]
    decide
  · exact Or.inl rfl

theorem holo_rows_code094 :
    ∀ i : Fin ((holoCoordinates directData).gram 94).dimension,
      HoloRowSound directData (94 : Fin 256) i := by
  apply holo_rows_of_natural directData 94 3 holo_dimension_code094
  intro j
  fin_cases j
  · exact holo_row_code094_index000
  · exact holo_row_code094_index001
  · exact holo_row_code094_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
