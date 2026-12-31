/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode076/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code076 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode076/Rows000To013.holo_rows_code076
   digest: Exact holo_rows_code076 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code076Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code076_index000 :
    HoloNaturalRow directData (76 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 76 0 9 (sortPair 0 9) 1
  · change directData.holoMaps[76]!.pairNumbers[0]! = 9
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 9 (sortPair 0 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 9) 0 0 12 4 76
      masks000 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[0]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index001 :
    HoloNaturalRow directData (76 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 76 1 74 (sortPair 1 8) 1
  · change directData.holoMaps[76]!.pairNumbers[1]! = 74
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 74 (sortPair 1 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 8) 8 0 4 4 76
      masks001 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[1]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index002 :
    HoloNaturalRow directData (76 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 76 2 1007 (sortPair 17 21) 1
  · change directData.holoMaps[76]!.pairNumbers[2]! = 1007
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 1007 (sortPair 17 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 21) 10 0 6 4 76
      masks017 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[2]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index003 :
    HoloNaturalRow directData (76 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 76 3 1336 (sortPair 24 28) 1
  · change directData.holoMaps[76]!.pairNumbers[3]! = 1336
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 1336 (sortPair 24 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 28) 10 2 6 6 76
      masks024 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[3]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index004 :
    HoloNaturalRow directData (76 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 76 4 1616 (sortPair 31 35) 1
  · change directData.holoMaps[76]!.pairNumbers[4]! = 1616
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 1616 (sortPair 31 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 35) 8 2 4 6 76
      masks031 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[4]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index005 :
    HoloNaturalRow directData (76 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 76 5 1847 (sortPair 38 42) 1
  · change directData.holoMaps[76]!.pairNumbers[5]! = 1847
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 1847 (sortPair 38 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 42) 9 0 5 4 76
      masks038 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[5]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index006 :
    HoloNaturalRow directData (76 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 76 6 2092 (sortPair 48 52) 1
  · change directData.holoMaps[76]!.pairNumbers[6]! = 2092
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 2092 (sortPair 48 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 52) 9 1 5 5 76
      masks048 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[6]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index007 :
    HoloNaturalRow directData (76 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 76 7 2237 (sortPair 58 62) 1
  · change directData.holoMaps[76]!.pairNumbers[7]! = 2237
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 2237 (sortPair 58 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 58 62) 8 1 4 5 76
      masks058 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[7]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index008 :
    HoloNaturalRow directData (76 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 76 8 142 (sortPair 2 11) 1
  · change directData.holoMaps[76]!.pairNumbers[8]! = 142
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 142 (sortPair 2 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 11) 8 8 4 12 76
      masks002 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[8]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index009 :
    HoloNaturalRow directData (76 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 76 9 205 (sortPair 3 10) 1
  · change directData.holoMaps[76]!.pairNumbers[9]! = 205
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 205 (sortPair 3 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 10) 0 8 12 12 76
      masks003 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[9]! = 1
    rw [holo_signs_code076]
    decide
  · exact Or.inl rfl

theorem holo_row_code076_index010 :
    HoloNaturalRow directData (76 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 76 10 271 (sortPair 4 13) (-1)
  · change directData.holoMaps[76]!.pairNumbers[10]! = 271
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 271 (sortPair 4 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 13) 4 0 8 4 76
      masks004 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[10]! = (-1)
    rw [holo_signs_code076]
    decide
  · exact Or.inr rfl

theorem holo_row_code076_index011 :
    HoloNaturalRow directData (76 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 76 11 332 (sortPair 5 12) (-1)
  · change directData.holoMaps[76]!.pairNumbers[11]! = 332
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 332 (sortPair 5 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 12) 12 0 0 4 76
      masks005 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[11]! = (-1)
    rw [holo_signs_code076]
    decide
  · exact Or.inr rfl

theorem holo_row_code076_index012 :
    HoloNaturalRow directData (76 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 76 12 396 (sortPair 6 15) (-1)
  · change directData.holoMaps[76]!.pairNumbers[12]! = 396
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 396 (sortPair 6 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 15) 12 8 0 12 76
      masks006 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[12]! = (-1)
    rw [holo_signs_code076]
    decide
  · exact Or.inr rfl

theorem holo_row_code076_index013 :
    HoloNaturalRow directData (76 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 76 13 455 (sortPair 7 14) (-1)
  · change directData.holoMaps[76]!.pairNumbers[13]! = 455
    rw [holo_numbers_code076]
    decide
  · exact row_decode_of_list_query directData 455 (sortPair 7 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 14) 4 8 8 12 76
      masks007 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[76]!.signs[13]! = (-1)
    rw [holo_signs_code076]
    decide
  · exact Or.inr rfl

theorem holo_rows_code076 :
    ∀ i : Fin ((holoCoordinates directData).gram 76).dimension,
      HoloRowSound directData (76 : Fin 256) i := by
  apply holo_rows_of_natural directData 76 14 holo_dimension_code076
  intro j
  fin_cases j
  · exact holo_row_code076_index000
  · exact holo_row_code076_index001
  · exact holo_row_code076_index002
  · exact holo_row_code076_index003
  · exact holo_row_code076_index004
  · exact holo_row_code076_index005
  · exact holo_row_code076_index006
  · exact holo_row_code076_index007
  · exact holo_row_code076_index008
  · exact holo_row_code076_index009
  · exact holo_row_code076_index010
  · exact holo_row_code076_index011
  · exact holo_row_code076_index012
  · exact holo_row_code076_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
