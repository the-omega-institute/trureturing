/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode145/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code145 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode145/Rows000To013.holo_rows_code145
   digest: Exact holo_rows_code145 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code145Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code145_index000 :
    HoloNaturalRow directData (145 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 145 0 50 (sortPair 0 50) 1
  · change directData.holoMaps[145]!.pairNumbers[0]! = 50
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 50 (sortPair 0 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 50) 0 0 1 9 145
      masks000 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[0]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index001 :
    HoloNaturalRow directData (145 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 145 1 242 (sortPair 3 47) 1
  · change directData.holoMaps[145]!.pairNumbers[1]! = 242
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 242 (sortPair 3 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 47) 0 8 1 1 145
      masks003 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[1]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index002 :
    HoloNaturalRow directData (145 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 145 2 492 (sortPair 7 51) 1
  · change directData.holoMaps[145]!.pairNumbers[2]! = 492
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 492 (sortPair 7 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 51) 4 8 5 1 145
      masks007 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[2]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index003 :
    HoloNaturalRow directData (145 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 145 3 723 (sortPair 11 52) 1
  · change directData.holoMaps[145]!.pairNumbers[3]! = 723
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 723 (sortPair 11 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 52) 4 12 5 5 145
      masks011 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[3]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index004 :
    HoloNaturalRow directData (145 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 145 4 938 (sortPair 15 53) 1
  · change directData.holoMaps[145]!.pairNumbers[4]! = 938
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 938 (sortPair 15 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 53) 0 12 1 5 145
      masks015 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[4]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index005 :
    HoloNaturalRow directData (145 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 145 5 1137 (sortPair 19 54) 1
  · change directData.holoMaps[145]!.pairNumbers[5]! = 1137
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1137 (sortPair 19 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 54) 2 8 3 1 145
      masks019 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[5]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index006 :
    HoloNaturalRow directData (145 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 145 6 1446 (sortPair 26 55) 1
  · change directData.holoMaps[145]!.pairNumbers[6]! = 1446
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1446 (sortPair 26 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 55) 2 10 3 3 145
      masks026 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[6]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index007 :
    HoloNaturalRow directData (145 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 145 7 1706 (sortPair 33 56) 1
  · change directData.holoMaps[145]!.pairNumbers[7]! = 1706
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1706 (sortPair 33 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 56) 0 10 1 3 145
      masks033 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[7]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index008 :
    HoloNaturalRow directData (145 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 145 8 179 (sortPair 2 48) (-1)
  · change directData.holoMaps[145]!.pairNumbers[8]! = 179
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 179 (sortPair 2 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 48) 8 8 9 1 145
      masks002 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[8]! = (-1)
    rw [holo_signs_code145]
    decide
  · exact Or.inr rfl

theorem holo_row_code145_index009 :
    HoloNaturalRow directData (145 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 145 9 115 (sortPair 1 49) (-1)
  · change directData.holoMaps[145]!.pairNumbers[9]! = 115
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 115 (sortPair 1 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 49) 8 0 9 9 145
      masks001 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[9]! = (-1)
    rw [holo_signs_code145]
    decide
  · exact Or.inr rfl

theorem holo_row_code145_index010 :
    HoloNaturalRow directData (145 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 145 10 1836 (sortPair 37 60) (-1)
  · change directData.holoMaps[145]!.pairNumbers[10]! = 1836
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1836 (sortPair 37 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 60) 1 0 0 9 145
      masks037 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[10]! = (-1)
    rw [holo_signs_code145]
    decide
  · exact Or.inr rfl

theorem holo_row_code145_index011 :
    HoloNaturalRow directData (145 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 145 11 1917 (sortPair 40 57) (-1)
  · change directData.holoMaps[145]!.pairNumbers[11]! = 1917
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1917 (sortPair 40 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 57) 1 8 0 1 145
      masks040 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[11]! = (-1)
    rw [holo_signs_code145]
    decide
  · exact Or.inr rfl

theorem holo_row_code145_index012 :
    HoloNaturalRow directData (145 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 145 12 1891 (sortPair 39 58) 1
  · change directData.holoMaps[145]!.pairNumbers[12]! = 1891
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1891 (sortPair 39 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 58) 9 8 8 1 145
      masks039 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[12]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_row_code145_index013 :
    HoloNaturalRow directData (145 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 145 13 1864 (sortPair 38 59) 1
  · change directData.holoMaps[145]!.pairNumbers[13]! = 1864
    rw [holo_numbers_code145]
    decide
  · exact row_decode_of_list_query directData 1864 (sortPair 38 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 59) 9 0 8 9 145
      masks038 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[145]!.signs[13]! = 1
    rw [holo_signs_code145]
    decide
  · exact Or.inl rfl

theorem holo_rows_code145 :
    ∀ i : Fin ((holoCoordinates directData).gram 145).dimension,
      HoloRowSound directData (145 : Fin 256) i := by
  apply holo_rows_of_natural directData 145 14 holo_dimension_code145
  intro j
  fin_cases j
  · exact holo_row_code145_index000
  · exact holo_row_code145_index001
  · exact holo_row_code145_index002
  · exact holo_row_code145_index003
  · exact holo_row_code145_index004
  · exact holo_row_code145_index005
  · exact holo_row_code145_index006
  · exact holo_row_code145_index007
  · exact holo_row_code145_index008
  · exact holo_row_code145_index009
  · exact holo_row_code145_index010
  · exact holo_row_code145_index011
  · exact holo_row_code145_index012
  · exact holo_row_code145_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
