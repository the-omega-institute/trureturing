/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode019/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code019 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode019/Rows000To013.holo_rows_code019
   digest: Exact holo_rows_code019 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code019Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code019_index000 :
    HoloNaturalRow directData (19 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 19 0 54 (sortPair 0 54) 1
  · change directData.holoMaps[19]!.pairNumbers[0]! = 54
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 54 (sortPair 0 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 54) 0 0 3 1 19
      masks000 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[0]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index001 :
    HoloNaturalRow directData (19 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 19 1 983 (sortPair 16 47) 1
  · change directData.holoMaps[19]!.pairNumbers[1]! = 983
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 983 (sortPair 16 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 47) 2 0 1 1 19
      masks016 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[1]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index002 :
    HoloNaturalRow directData (19 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 19 2 1034 (sortPair 17 48) 1
  · change directData.holoMaps[19]!.pairNumbers[2]! = 1034
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1034 (sortPair 17 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 48) 10 0 9 1 19
      masks017 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[2]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index003 :
    HoloNaturalRow directData (19 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 19 3 1084 (sortPair 18 49) 1
  · change directData.holoMaps[19]!.pairNumbers[3]! = 1084
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1084 (sortPair 18 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 49) 10 8 9 9 19
      masks018 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[3]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index004 :
    HoloNaturalRow directData (19 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 19 4 1133 (sortPair 19 50) 1
  · change directData.holoMaps[19]!.pairNumbers[4]! = 1133
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1133 (sortPair 19 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 50) 2 8 1 9 19
      masks019 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[4]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index005 :
    HoloNaturalRow directData (19 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 19 5 1181 (sortPair 20 51) 1
  · change directData.holoMaps[19]!.pairNumbers[5]! = 1181
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1181 (sortPair 20 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 51) 6 0 5 1 19
      masks020 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[5]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index006 :
    HoloNaturalRow directData (19 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 19 6 1228 (sortPair 21 52) 1
  · change directData.holoMaps[19]!.pairNumbers[6]! = 1228
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1228 (sortPair 21 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 52) 6 4 5 5 19
      masks021 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[6]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index007 :
    HoloNaturalRow directData (19 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 19 7 1274 (sortPair 22 53) 1
  · change directData.holoMaps[19]!.pairNumbers[7]! = 1274
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1274 (sortPair 22 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 53) 2 4 1 5 19
      masks022 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[7]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index008 :
    HoloNaturalRow directData (19 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 19 8 1321 (sortPair 23 56) 1
  · change directData.holoMaps[19]!.pairNumbers[8]! = 1321
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1321 (sortPair 23 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 56) 2 2 1 3 19
      masks023 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[8]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index009 :
    HoloNaturalRow directData (19 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 19 9 1600 (sortPair 30 55) 1
  · change directData.holoMaps[19]!.pairNumbers[9]! = 1600
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1600 (sortPair 30 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 55) 0 2 3 3 19
      masks030 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[9]! = 1
    rw [holo_signs_code019]
    decide
  · exact Or.inl rfl

theorem holo_row_code019_index010 :
    HoloNaturalRow directData (19 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 19 10 1840 (sortPair 37 64) (-1)
  · change directData.holoMaps[19]!.pairNumbers[10]! = 1840
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 1840 (sortPair 37 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 64) 1 0 2 1 19
      masks037 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[10]! = (-1)
    rw [holo_signs_code019]
    decide
  · exact Or.inr rfl

theorem holo_row_code019_index011 :
    HoloNaturalRow directData (19 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 19 11 2015 (sortPair 44 57) (-1)
  · change directData.holoMaps[19]!.pairNumbers[11]! = 2015
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 2015 (sortPair 44 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 57) 3 0 0 1 19
      masks044 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[11]! = (-1)
    rw [holo_signs_code019]
    decide
  · exact Or.inr rfl

theorem holo_row_code019_index012 :
    HoloNaturalRow directData (19 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 19 12 2046 (sortPair 45 66) (-1)
  · change directData.holoMaps[19]!.pairNumbers[12]! = 2046
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 2046 (sortPair 45 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 66) 3 2 0 3 19
      masks045 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[12]! = (-1)
    rw [holo_signs_code019]
    decide
  · exact Or.inr rfl

theorem holo_row_code019_index013 :
    HoloNaturalRow directData (19 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 19 13 2066 (sortPair 46 65) (-1)
  · change directData.holoMaps[19]!.pairNumbers[13]! = 2066
    rw [holo_numbers_code019]
    decide
  · exact row_decode_of_list_query directData 2066 (sortPair 46 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 65) 1 2 2 3 19
      masks046 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[19]!.signs[13]! = (-1)
    rw [holo_signs_code019]
    decide
  · exact Or.inr rfl

theorem holo_rows_code019 :
    ∀ i : Fin ((holoCoordinates directData).gram 19).dimension,
      HoloRowSound directData (19 : Fin 256) i := by
  apply holo_rows_of_natural directData 19 14 holo_dimension_code019
  intro j
  fin_cases j
  · exact holo_row_code019_index000
  · exact holo_row_code019_index001
  · exact holo_row_code019_index002
  · exact holo_row_code019_index003
  · exact holo_row_code019_index004
  · exact holo_row_code019_index005
  · exact holo_row_code019_index006
  · exact holo_row_code019_index007
  · exact holo_row_code019_index008
  · exact holo_row_code019_index009
  · exact holo_row_code019_index010
  · exact holo_row_code019_index011
  · exact holo_row_code019_index012
  · exact holo_row_code019_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
