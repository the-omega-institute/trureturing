/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode073/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code073 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode073/Rows000To008.holo_rows_code073
   digest: Exact holo_rows_code073 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code073Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code073_index000 :
    HoloNaturalRow directData (73 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 73 0 109 (sortPair 1 43) 1
  · change directData.holoMaps[73]!.pairNumbers[0]! = 109
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 109 (sortPair 1 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 43) 8 0 1 4 73
      masks001 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[0]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_row_code073_index001 :
    HoloNaturalRow directData (73 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 73 1 764 (sortPair 12 38) 1
  · change directData.holoMaps[73]!.pairNumbers[1]! = 764
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 764 (sortPair 12 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 38) 0 4 9 0 73
      masks012 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[1]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_row_code073_index002 :
    HoloNaturalRow directData (73 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 73 2 817 (sortPair 13 37) 1
  · change directData.holoMaps[73]!.pairNumbers[2]! = 817
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 817 (sortPair 13 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 37) 8 4 1 0 73
      masks013 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[2]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_row_code073_index003 :
    HoloNaturalRow directData (73 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 73 3 873 (sortPair 14 40) 1
  · change directData.holoMaps[73]!.pairNumbers[3]! = 873
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 873 (sortPair 14 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 40) 8 12 1 8 73
      masks014 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[3]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_row_code073_index004 :
    HoloNaturalRow directData (73 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 73 4 924 (sortPair 15 39) 1
  · change directData.holoMaps[73]!.pairNumbers[4]! = 924
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 924 (sortPair 15 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 39) 0 12 9 8 73
      masks015 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[4]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_row_code073_index005 :
    HoloNaturalRow directData (73 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 73 5 599 (sortPair 9 41) (-1)
  · change directData.holoMaps[73]!.pairNumbers[5]! = 599
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 599 (sortPair 9 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 41) 12 4 5 0 73
      masks009 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[5]! = (-1)
    rw [holo_signs_code073]
    decide
  · exact Or.inr rfl

theorem holo_row_code073_index006 :
    HoloNaturalRow directData (73 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 73 6 362 (sortPair 5 42) (-1)
  · change directData.holoMaps[73]!.pairNumbers[6]! = 362
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 362 (sortPair 5 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 42) 12 0 5 4 73
      masks005 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[6]! = (-1)
    rw [holo_signs_code073]
    decide
  · exact Or.inr rfl

theorem holo_row_code073_index007 :
    HoloNaturalRow directData (73 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 73 7 2103 (sortPair 48 63) 1
  · change directData.holoMaps[73]!.pairNumbers[7]! = 2103
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 2103 (sortPair 48 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 63) 9 1 0 5 73
      masks048 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[7]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_row_code073_index008 :
    HoloNaturalRow directData (73 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 73 8 2178 (sortPair 53 58) 1
  · change directData.holoMaps[73]!.pairNumbers[8]! = 2178
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 2178 (sortPair 53 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 58) 1 5 8 1 73
      masks053 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[8]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_rows_code073 :
    ∀ i : Fin ((holoCoordinates directData).gram 73).dimension,
      HoloRowSound directData (73 : Fin 256) i := by
  apply holo_rows_of_natural directData 73 9 holo_dimension_code073
  intro j
  fin_cases j
  · exact holo_row_code073_index000
  · exact holo_row_code073_index001
  · exact holo_row_code073_index002
  · exact holo_row_code073_index003
  · exact holo_row_code073_index004
  · exact holo_row_code073_index005
  · exact holo_row_code073_index006
  · exact holo_row_code073_index007
  · exact holo_row_code073_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
