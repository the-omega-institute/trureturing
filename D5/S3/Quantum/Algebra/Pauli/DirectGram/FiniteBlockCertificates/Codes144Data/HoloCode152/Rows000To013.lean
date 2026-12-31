/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode152/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code152 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode152/Rows000To013.holo_rows_code152
   digest: Exact holo_rows_code152 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code152Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code152_index000 :
    HoloNaturalRow directData (152 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 152 0 59 (sortPair 0 59) 1
  · change directData.holoMaps[152]!.pairNumbers[0]! = 59
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 59 (sortPair 0 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 59) 0 0 8 9 152
      masks000 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[0]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index001 :
    HoloNaturalRow directData (152 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 152 1 188 (sortPair 2 57) 1
  · change directData.holoMaps[152]!.pairNumbers[1]! = 188
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 188 (sortPair 2 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 57) 8 8 0 1 152
      masks002 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[1]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index002 :
    HoloNaturalRow directData (152 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 152 2 442 (sortPair 6 61) 1
  · change directData.holoMaps[152]!.pairNumbers[2]! = 442
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 442 (sortPair 6 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 61) 12 8 4 1 152
      masks006 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[2]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index003 :
    HoloNaturalRow directData (152 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 152 3 677 (sortPair 10 62) 1
  · change directData.holoMaps[152]!.pairNumbers[3]! = 677
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 677 (sortPair 10 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 62) 12 12 4 5 152
      masks010 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[3]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index004 :
    HoloNaturalRow directData (152 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 152 4 896 (sortPair 14 63) 1
  · change directData.holoMaps[152]!.pairNumbers[4]! = 896
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 896 (sortPair 14 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 63) 8 12 0 5 152
      masks014 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[4]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index005 :
    HoloNaturalRow directData (152 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 152 5 1099 (sortPair 18 64) 1
  · change directData.holoMaps[152]!.pairNumbers[5]! = 1099
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1099 (sortPair 18 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 64) 10 8 2 1 152
      masks018 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[5]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index006 :
    HoloNaturalRow directData (152 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 152 6 1415 (sortPair 25 65) 1
  · change directData.holoMaps[152]!.pairNumbers[6]! = 1415
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1415 (sortPair 25 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 65) 10 10 2 3 152
      masks025 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[6]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index007 :
    HoloNaturalRow directData (152 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 152 7 1682 (sortPair 32 66) 1
  · change directData.holoMaps[152]!.pairNumbers[7]! = 1682
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1682 (sortPair 32 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 66) 8 10 0 3 152
      masks032 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[7]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index008 :
    HoloNaturalRow directData (152 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 152 8 126 (sortPair 1 60) (-1)
  · change directData.holoMaps[152]!.pairNumbers[8]! = 126
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 126 (sortPair 1 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 60) 8 0 0 9 152
      masks001 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[8]! = (-1)
    rw [holo_signs_code152]
    decide
  · exact Or.inr rfl

theorem holo_row_code152_index009 :
    HoloNaturalRow directData (152 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 152 9 253 (sortPair 3 58) (-1)
  · change directData.holoMaps[152]!.pairNumbers[9]! = 253
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 253 (sortPair 3 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 58) 0 8 8 1 152
      masks003 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[9]! = (-1)
    rw [holo_signs_code152]
    decide
  · exact Or.inr rfl

theorem holo_row_code152_index010 :
    HoloNaturalRow directData (152 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 152 10 1880 (sortPair 39 47) (-1)
  · change directData.holoMaps[152]!.pairNumbers[10]! = 1880
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1880 (sortPair 39 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 47) 9 8 1 1 152
      masks039 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[10]! = (-1)
    rw [holo_signs_code152]
    decide
  · exact Or.inr rfl

theorem holo_row_code152_index011 :
    HoloNaturalRow directData (152 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 152 11 1825 (sortPair 37 49) (-1)
  · change directData.holoMaps[152]!.pairNumbers[11]! = 1825
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1825 (sortPair 37 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 49) 1 0 9 9 152
      masks037 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[11]! = (-1)
    rw [holo_signs_code152]
    decide
  · exact Or.inr rfl

theorem holo_row_code152_index012 :
    HoloNaturalRow directData (152 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 152 12 1908 (sortPair 40 48) 1
  · change directData.holoMaps[152]!.pairNumbers[12]! = 1908
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1908 (sortPair 40 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 48) 1 8 9 1 152
      masks040 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[12]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index013 :
    HoloNaturalRow directData (152 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 152 13 1855 (sortPair 38 50) 1
  · change directData.holoMaps[152]!.pairNumbers[13]! = 1855
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1855 (sortPair 38 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 50) 9 0 1 9 152
      masks038 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[13]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_rows_code152 :
    ∀ i : Fin ((holoCoordinates directData).gram 152).dimension,
      HoloRowSound directData (152 : Fin 256) i := by
  apply holo_rows_of_natural directData 152 14 holo_dimension_code152
  intro j
  fin_cases j
  · exact holo_row_code152_index000
  · exact holo_row_code152_index001
  · exact holo_row_code152_index002
  · exact holo_row_code152_index003
  · exact holo_row_code152_index004
  · exact holo_row_code152_index005
  · exact holo_row_code152_index006
  · exact holo_row_code152_index007
  · exact holo_row_code152_index008
  · exact holo_row_code152_index009
  · exact holo_row_code152_index010
  · exact holo_row_code152_index011
  · exact holo_row_code152_index012
  · exact holo_row_code152_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
