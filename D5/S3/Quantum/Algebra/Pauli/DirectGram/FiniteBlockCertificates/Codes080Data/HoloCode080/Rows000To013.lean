/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode080/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code080 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode080/Rows000To013.holo_rows_code080
   digest: Exact holo_rows_code080 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code080Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code080_index000 :
    HoloNaturalRow directData (80 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 80 0 63 (sortPair 0 63) 1
  · change directData.holoMaps[80]!.pairNumbers[0]! = 63
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 63 (sortPair 0 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 63) 0 0 0 5 80
      masks000 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[0]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index001 :
    HoloNaturalRow directData (80 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 80 1 783 (sortPair 12 57) 1
  · change directData.holoMaps[80]!.pairNumbers[1]! = 783
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 783 (sortPair 12 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 57) 0 4 0 1 80
      masks012 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[1]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index002 :
    HoloNaturalRow directData (80 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 80 2 838 (sortPair 13 58) 1
  · change directData.holoMaps[80]!.pairNumbers[2]! = 838
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 838 (sortPair 13 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 58) 8 4 8 1 80
      masks013 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[2]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index003 :
    HoloNaturalRow directData (80 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 80 3 892 (sortPair 14 59) 1
  · change directData.holoMaps[80]!.pairNumbers[3]! = 892
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 892 (sortPair 14 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 59) 8 12 8 9 80
      masks014 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[3]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index004 :
    HoloNaturalRow directData (80 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 80 4 945 (sortPair 15 60) 1
  · change directData.holoMaps[80]!.pairNumbers[4]! = 945
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 945 (sortPair 15 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 60) 0 12 0 9 80
      masks015 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[4]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index005 :
    HoloNaturalRow directData (80 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 80 5 1285 (sortPair 22 64) 1
  · change directData.holoMaps[80]!.pairNumbers[5]! = 1285
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1285 (sortPair 22 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 64) 2 4 2 1 80
      masks022 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[5]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index006 :
    HoloNaturalRow directData (80 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 80 6 1573 (sortPair 29 65) 1
  · change directData.holoMaps[80]!.pairNumbers[6]! = 1573
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1573 (sortPair 29 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 65) 2 6 2 3 80
      masks029 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[6]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index007 :
    HoloNaturalRow directData (80 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 80 7 1812 (sortPair 36 66) 1
  · change directData.holoMaps[80]!.pairNumbers[7]! = 1812
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1812 (sortPair 36 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 66) 0 6 0 3 80
      masks036 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[7]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index008 :
    HoloNaturalRow directData (80 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 80 8 561 (sortPair 8 61) (-1)
  · change directData.holoMaps[80]!.pairNumbers[8]! = 561
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 561 (sortPair 8 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 61) 4 4 4 1 80
      masks008 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[8]! = (-1)
    rw [holo_signs_code080]
    decide
  · exact Or.inr rfl

theorem holo_row_code080_index009 :
    HoloNaturalRow directData (80 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 80 9 320 (sortPair 4 62) (-1)
  · change directData.holoMaps[80]!.pairNumbers[9]! = 320
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 320 (sortPair 4 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 62) 4 0 4 5 80
      masks004 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[9]! = (-1)
    rw [holo_signs_code080]
    decide
  · exact Or.inr rfl

theorem holo_row_code080_index010 :
    HoloNaturalRow directData (80 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 80 10 1982 (sortPair 43 47) (-1)
  · change directData.holoMaps[80]!.pairNumbers[10]! = 1982
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1982 (sortPair 43 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 47) 1 4 1 1 80
      masks043 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[10]! = (-1)
    rw [holo_signs_code080]
    decide
  · exact Or.inr rfl

theorem holo_row_code080_index011 :
    HoloNaturalRow directData (80 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 80 11 1829 (sortPair 37 53) (-1)
  · change directData.holoMaps[80]!.pairNumbers[11]! = 1829
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1829 (sortPair 37 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 53) 1 0 1 5 80
      masks037 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[11]! = (-1)
    rw [holo_signs_code080]
    decide
  · exact Or.inr rfl

theorem holo_row_code080_index012 :
    HoloNaturalRow directData (80 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 80 12 1938 (sortPair 41 52) 1
  · change directData.holoMaps[80]!.pairNumbers[12]! = 1938
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1938 (sortPair 41 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 52) 5 0 5 5 80
      masks041 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[12]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index013 :
    HoloNaturalRow directData (80 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 80 13 1962 (sortPair 42 51) 1
  · change directData.holoMaps[80]!.pairNumbers[13]! = 1962
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1962 (sortPair 42 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 51) 5 4 5 1 80
      masks042 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[13]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_rows_code080 :
    ∀ i : Fin ((holoCoordinates directData).gram 80).dimension,
      HoloRowSound directData (80 : Fin 256) i := by
  apply holo_rows_of_natural directData 80 14 holo_dimension_code080
  intro j
  fin_cases j
  · exact holo_row_code080_index000
  · exact holo_row_code080_index001
  · exact holo_row_code080_index002
  · exact holo_row_code080_index003
  · exact holo_row_code080_index004
  · exact holo_row_code080_index005
  · exact holo_row_code080_index006
  · exact holo_row_code080_index007
  · exact holo_row_code080_index008
  · exact holo_row_code080_index009
  · exact holo_row_code080_index010
  · exact holo_row_code080_index011
  · exact holo_row_code080_index012
  · exact holo_row_code080_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
