/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode065/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code065 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode065/Rows000To013.holo_rows_code065
   digest: Exact holo_rows_code065 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code065Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code065_index000 :
    HoloNaturalRow directData (65 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 65 0 43 (sortPair 0 43) 1
  · change directData.holoMaps[65]!.pairNumbers[0]! = 43
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 43 (sortPair 0 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 43) 0 0 1 4 65
      masks000 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[0]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index001 :
    HoloNaturalRow directData (65 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 65 1 763 (sortPair 12 37) 1
  · change directData.holoMaps[65]!.pairNumbers[1]! = 763
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 763 (sortPair 12 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 37) 0 4 1 0 65
      masks012 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[1]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index002 :
    HoloNaturalRow directData (65 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 65 2 818 (sortPair 13 38) 1
  · change directData.holoMaps[65]!.pairNumbers[2]! = 818
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 818 (sortPair 13 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 38) 8 4 9 0 65
      masks013 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[2]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index003 :
    HoloNaturalRow directData (65 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 65 3 872 (sortPair 14 39) 1
  · change directData.holoMaps[65]!.pairNumbers[3]! = 872
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 872 (sortPair 14 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 39) 8 12 9 8 65
      masks014 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[3]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index004 :
    HoloNaturalRow directData (65 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 65 4 925 (sortPair 15 40) 1
  · change directData.holoMaps[65]!.pairNumbers[4]! = 925
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 925 (sortPair 15 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 40) 0 12 1 8 65
      masks015 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[4]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index005 :
    HoloNaturalRow directData (65 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 65 5 1265 (sortPair 22 44) 1
  · change directData.holoMaps[65]!.pairNumbers[5]! = 1265
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 1265 (sortPair 22 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 44) 2 4 3 0 65
      masks022 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[5]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index006 :
    HoloNaturalRow directData (65 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 65 6 1553 (sortPair 29 45) 1
  · change directData.holoMaps[65]!.pairNumbers[6]! = 1553
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 1553 (sortPair 29 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 45) 2 6 3 2 65
      masks029 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[6]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index007 :
    HoloNaturalRow directData (65 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 65 7 1792 (sortPair 36 46) 1
  · change directData.holoMaps[65]!.pairNumbers[7]! = 1792
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 1792 (sortPair 36 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 46) 0 6 1 2 65
      masks036 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[7]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index008 :
    HoloNaturalRow directData (65 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 65 8 541 (sortPair 8 41) (-1)
  · change directData.holoMaps[65]!.pairNumbers[8]! = 541
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 541 (sortPair 8 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 41) 4 4 5 0 65
      masks008 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[8]! = (-1)
    rw [holo_signs_code065]
    decide
  · exact Or.inr rfl

theorem holo_row_code065_index009 :
    HoloNaturalRow directData (65 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 65 9 300 (sortPair 4 42) (-1)
  · change directData.holoMaps[65]!.pairNumbers[9]! = 300
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 300 (sortPair 4 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 42) 4 0 5 4 65
      masks004 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[9]! = (-1)
    rw [holo_signs_code065]
    decide
  · exact Or.inr rfl

theorem holo_row_code065_index010 :
    HoloNaturalRow directData (65 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 65 10 2084 (sortPair 47 63) 1
  · change directData.holoMaps[65]!.pairNumbers[10]! = 2084
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 2084 (sortPair 47 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 63) 1 1 0 5 65
      masks047 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[10]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index011 :
    HoloNaturalRow directData (65 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 65 11 2177 (sortPair 53 57) 1
  · change directData.holoMaps[65]!.pairNumbers[11]! = 2177
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 2177 (sortPair 53 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 57) 1 5 0 1 65
      masks053 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[11]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index012 :
    HoloNaturalRow directData (65 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 65 12 2167 (sortPair 52 61) (-1)
  · change directData.holoMaps[65]!.pairNumbers[12]! = 2167
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 2167 (sortPair 52 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 61) 5 5 4 1 65
      masks052 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[12]! = (-1)
    rw [holo_signs_code065]
    decide
  · exact Or.inr rfl

theorem holo_row_code065_index013 :
    HoloNaturalRow directData (65 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 65 13 2153 (sortPair 51 62) (-1)
  · change directData.holoMaps[65]!.pairNumbers[13]! = 2153
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 2153 (sortPair 51 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 62) 5 1 4 5 65
      masks051 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[13]! = (-1)
    rw [holo_signs_code065]
    decide
  · exact Or.inr rfl

theorem holo_rows_code065 :
    ∀ i : Fin ((holoCoordinates directData).gram 65).dimension,
      HoloRowSound directData (65 : Fin 256) i := by
  apply holo_rows_of_natural directData 65 14 holo_dimension_code065
  intro j
  fin_cases j
  · exact holo_row_code065_index000
  · exact holo_row_code065_index001
  · exact holo_row_code065_index002
  · exact holo_row_code065_index003
  · exact holo_row_code065_index004
  · exact holo_row_code065_index005
  · exact holo_row_code065_index006
  · exact holo_row_code065_index007
  · exact holo_row_code065_index008
  · exact holo_row_code065_index009
  · exact holo_row_code065_index010
  · exact holo_row_code065_index011
  · exact holo_row_code065_index012
  · exact holo_row_code065_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
