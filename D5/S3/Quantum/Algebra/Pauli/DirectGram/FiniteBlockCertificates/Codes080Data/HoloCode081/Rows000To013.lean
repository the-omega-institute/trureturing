/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode081/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code081 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode081/Rows000To013.holo_rows_code081
   digest: Exact holo_rows_code081 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code081Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code081_index000 :
    HoloNaturalRow directData (81 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 81 0 53 (sortPair 0 53) 1
  · change directData.holoMaps[81]!.pairNumbers[0]! = 53
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 53 (sortPair 0 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 53) 0 0 1 5 81
      masks000 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[0]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index001 :
    HoloNaturalRow directData (81 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 81 1 773 (sortPair 12 47) 1
  · change directData.holoMaps[81]!.pairNumbers[1]! = 773
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 773 (sortPair 12 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 47) 0 4 1 1 81
      masks012 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[1]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index002 :
    HoloNaturalRow directData (81 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 81 2 828 (sortPair 13 48) 1
  · change directData.holoMaps[81]!.pairNumbers[2]! = 828
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 828 (sortPair 13 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 48) 8 4 9 1 81
      masks013 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[2]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index003 :
    HoloNaturalRow directData (81 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 81 3 882 (sortPair 14 49) 1
  · change directData.holoMaps[81]!.pairNumbers[3]! = 882
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 882 (sortPair 14 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 49) 8 12 9 9 81
      masks014 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[3]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index004 :
    HoloNaturalRow directData (81 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 81 4 935 (sortPair 15 50) 1
  · change directData.holoMaps[81]!.pairNumbers[4]! = 935
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 935 (sortPair 15 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 50) 0 12 1 9 81
      masks015 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[4]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index005 :
    HoloNaturalRow directData (81 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 81 5 1275 (sortPair 22 54) 1
  · change directData.holoMaps[81]!.pairNumbers[5]! = 1275
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1275 (sortPair 22 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 54) 2 4 3 1 81
      masks022 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[5]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index006 :
    HoloNaturalRow directData (81 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 81 6 1563 (sortPair 29 55) 1
  · change directData.holoMaps[81]!.pairNumbers[6]! = 1563
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1563 (sortPair 29 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 55) 2 6 3 3 81
      masks029 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[6]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index007 :
    HoloNaturalRow directData (81 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 81 7 1802 (sortPair 36 56) 1
  · change directData.holoMaps[81]!.pairNumbers[7]! = 1802
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1802 (sortPair 36 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 56) 0 6 1 3 81
      masks036 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[7]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index008 :
    HoloNaturalRow directData (81 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 81 8 551 (sortPair 8 51) (-1)
  · change directData.holoMaps[81]!.pairNumbers[8]! = 551
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 551 (sortPair 8 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 51) 4 4 5 1 81
      masks008 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[8]! = (-1)
    rw [holo_signs_code081]
    decide
  · exact Or.inr rfl

theorem holo_row_code081_index009 :
    HoloNaturalRow directData (81 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 81 9 310 (sortPair 4 52) (-1)
  · change directData.holoMaps[81]!.pairNumbers[9]! = 310
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 310 (sortPair 4 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 52) 4 0 5 5 81
      masks004 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[9]! = (-1)
    rw [holo_signs_code081]
    decide
  · exact Or.inr rfl

theorem holo_row_code081_index010 :
    HoloNaturalRow directData (81 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 81 10 1839 (sortPair 37 63) (-1)
  · change directData.holoMaps[81]!.pairNumbers[10]! = 1839
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1839 (sortPair 37 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 63) 1 0 0 5 81
      masks037 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[10]! = (-1)
    rw [holo_signs_code081]
    decide
  · exact Or.inr rfl

theorem holo_row_code081_index011 :
    HoloNaturalRow directData (81 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 81 11 1992 (sortPair 43 57) (-1)
  · change directData.holoMaps[81]!.pairNumbers[11]! = 1992
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1992 (sortPair 43 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 57) 1 4 0 1 81
      masks043 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[11]! = (-1)
    rw [holo_signs_code081]
    decide
  · exact Or.inr rfl

theorem holo_row_code081_index012 :
    HoloNaturalRow directData (81 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 81 12 1972 (sortPair 42 61) 1
  · change directData.holoMaps[81]!.pairNumbers[12]! = 1972
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1972 (sortPair 42 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 61) 5 4 4 1 81
      masks042 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[12]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_row_code081_index013 :
    HoloNaturalRow directData (81 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 81 13 1948 (sortPair 41 62) 1
  · change directData.holoMaps[81]!.pairNumbers[13]! = 1948
    rw [holo_numbers_code081]
    decide
  · exact row_decode_of_list_query directData 1948 (sortPair 41 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 62) 5 0 4 5 81
      masks041 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[81]!.signs[13]! = 1
    rw [holo_signs_code081]
    decide
  · exact Or.inl rfl

theorem holo_rows_code081 :
    ∀ i : Fin ((holoCoordinates directData).gram 81).dimension,
      HoloRowSound directData (81 : Fin 256) i := by
  apply holo_rows_of_natural directData 81 14 holo_dimension_code081
  intro j
  fin_cases j
  · exact holo_row_code081_index000
  · exact holo_row_code081_index001
  · exact holo_row_code081_index002
  · exact holo_row_code081_index003
  · exact holo_row_code081_index004
  · exact holo_row_code081_index005
  · exact holo_row_code081_index006
  · exact holo_row_code081_index007
  · exact holo_row_code081_index008
  · exact holo_row_code081_index009
  · exact holo_row_code081_index010
  · exact holo_row_code081_index011
  · exact holo_row_code081_index012
  · exact holo_row_code081_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
