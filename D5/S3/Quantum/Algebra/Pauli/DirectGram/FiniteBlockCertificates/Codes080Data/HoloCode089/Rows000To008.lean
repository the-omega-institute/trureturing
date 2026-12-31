/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode089/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code089 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode089/Rows000To008.holo_rows_code089
   digest: Exact holo_rows_code089 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code089Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code089_index000 :
    HoloNaturalRow directData (89 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 89 0 119 (sortPair 1 53) 1
  · change directData.holoMaps[89]!.pairNumbers[0]! = 119
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 119 (sortPair 1 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 53) 8 0 1 5 89
      masks001 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[0]! = 1
    rw [holo_signs_code089]
    decide
  · exact Or.inl rfl

theorem holo_row_code089_index001 :
    HoloNaturalRow directData (89 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 89 1 774 (sortPair 12 48) 1
  · change directData.holoMaps[89]!.pairNumbers[1]! = 774
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 774 (sortPair 12 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 48) 0 4 9 1 89
      masks012 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[1]! = 1
    rw [holo_signs_code089]
    decide
  · exact Or.inl rfl

theorem holo_row_code089_index002 :
    HoloNaturalRow directData (89 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 89 2 827 (sortPair 13 47) 1
  · change directData.holoMaps[89]!.pairNumbers[2]! = 827
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 827 (sortPair 13 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 47) 8 4 1 1 89
      masks013 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[2]! = 1
    rw [holo_signs_code089]
    decide
  · exact Or.inl rfl

theorem holo_row_code089_index003 :
    HoloNaturalRow directData (89 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 89 3 883 (sortPair 14 50) 1
  · change directData.holoMaps[89]!.pairNumbers[3]! = 883
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 883 (sortPair 14 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 50) 8 12 1 9 89
      masks014 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[3]! = 1
    rw [holo_signs_code089]
    decide
  · exact Or.inl rfl

theorem holo_row_code089_index004 :
    HoloNaturalRow directData (89 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 89 4 934 (sortPair 15 49) 1
  · change directData.holoMaps[89]!.pairNumbers[4]! = 934
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 934 (sortPair 15 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 49) 0 12 9 9 89
      masks015 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[4]! = 1
    rw [holo_signs_code089]
    decide
  · exact Or.inl rfl

theorem holo_row_code089_index005 :
    HoloNaturalRow directData (89 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 89 5 609 (sortPair 9 51) (-1)
  · change directData.holoMaps[89]!.pairNumbers[5]! = 609
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 609 (sortPair 9 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 51) 12 4 5 1 89
      masks009 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[5]! = (-1)
    rw [holo_signs_code089]
    decide
  · exact Or.inr rfl

theorem holo_row_code089_index006 :
    HoloNaturalRow directData (89 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 89 6 372 (sortPair 5 52) (-1)
  · change directData.holoMaps[89]!.pairNumbers[6]! = 372
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 372 (sortPair 5 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 52) 12 0 5 5 89
      masks005 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[6]! = (-1)
    rw [holo_signs_code089]
    decide
  · exact Or.inr rfl

theorem holo_row_code089_index007 :
    HoloNaturalRow directData (89 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 89 7 1868 (sortPair 38 63) (-1)
  · change directData.holoMaps[89]!.pairNumbers[7]! = 1868
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 1868 (sortPair 38 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 63) 9 0 0 5 89
      masks038 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[7]! = (-1)
    rw [holo_signs_code089]
    decide
  · exact Or.inr rfl

theorem holo_row_code089_index008 :
    HoloNaturalRow directData (89 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 89 8 1993 (sortPair 43 58) (-1)
  · change directData.holoMaps[89]!.pairNumbers[8]! = 1993
    rw [holo_numbers_code089]
    decide
  · exact row_decode_of_list_query directData 1993 (sortPair 43 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 58) 1 4 8 1 89
      masks043 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[89]!.signs[8]! = (-1)
    rw [holo_signs_code089]
    decide
  · exact Or.inr rfl

theorem holo_rows_code089 :
    ∀ i : Fin ((holoCoordinates directData).gram 89).dimension,
      HoloRowSound directData (89 : Fin 256) i := by
  apply holo_rows_of_natural directData 89 9 holo_dimension_code089
  intro j
  fin_cases j
  · exact holo_row_code089_index000
  · exact holo_row_code089_index001
  · exact holo_row_code089_index002
  · exact holo_row_code089_index003
  · exact holo_row_code089_index004
  · exact holo_row_code089_index005
  · exact holo_row_code089_index006
  · exact holo_row_code089_index007
  · exact holo_row_code089_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
