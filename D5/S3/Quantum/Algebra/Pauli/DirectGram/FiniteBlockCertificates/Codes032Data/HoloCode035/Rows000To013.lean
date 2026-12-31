/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode035/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code035 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode035/Rows000To013.holo_rows_code035
   digest: Exact holo_rows_code035 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code035Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code035_index000 :
    HoloNaturalRow directData (35 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 35 0 45 (sortPair 0 45) 1
  · change directData.holoMaps[35]!.pairNumbers[0]! = 45
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 45 (sortPair 0 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 45) 0 0 3 2 35
      masks000 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[0]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index001 :
    HoloNaturalRow directData (35 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 35 1 1302 (sortPair 23 37) 1
  · change directData.holoMaps[35]!.pairNumbers[1]! = 1302
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1302 (sortPair 23 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 37) 2 2 1 0 35
      masks023 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[1]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index002 :
    HoloNaturalRow directData (35 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 35 2 1346 (sortPair 24 38) 1
  · change directData.holoMaps[35]!.pairNumbers[2]! = 1346
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1346 (sortPair 24 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 38) 10 2 9 0 35
      masks024 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[2]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index003 :
    HoloNaturalRow directData (35 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 35 3 1389 (sortPair 25 39) 1
  · change directData.holoMaps[35]!.pairNumbers[3]! = 1389
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1389 (sortPair 25 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 39) 10 10 9 8 35
      masks025 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[3]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index004 :
    HoloNaturalRow directData (35 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 35 4 1431 (sortPair 26 40) 1
  · change directData.holoMaps[35]!.pairNumbers[4]! = 1431
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1431 (sortPair 26 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 40) 2 10 1 8 35
      masks026 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[4]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index005 :
    HoloNaturalRow directData (35 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 35 5 1472 (sortPair 27 41) 1
  · change directData.holoMaps[35]!.pairNumbers[5]! = 1472
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1472 (sortPair 27 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 41) 6 2 5 0 35
      masks027 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[5]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index006 :
    HoloNaturalRow directData (35 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 35 6 1512 (sortPair 28 42) 1
  · change directData.holoMaps[35]!.pairNumbers[6]! = 1512
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1512 (sortPair 28 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 42) 6 6 5 4 35
      masks028 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[6]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index007 :
    HoloNaturalRow directData (35 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 35 7 1551 (sortPair 29 43) 1
  · change directData.holoMaps[35]!.pairNumbers[7]! = 1551
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1551 (sortPair 29 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 43) 2 6 1 4 35
      masks029 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[7]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index008 :
    HoloNaturalRow directData (35 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 35 8 982 (sortPair 16 46) (-1)
  · change directData.holoMaps[35]!.pairNumbers[8]! = 982
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 982 (sortPair 16 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 46) 2 0 1 2 35
      masks016 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[8]! = (-1)
    rw [holo_signs_code035]
    decide
  · exact Or.inr rfl

theorem holo_row_code035_index009 :
    HoloNaturalRow directData (35 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 35 9 1589 (sortPair 30 44) (-1)
  · change directData.holoMaps[35]!.pairNumbers[9]! = 1589
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1589 (sortPair 30 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 44) 0 2 3 0 35
      masks030 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[9]! = (-1)
    rw [holo_signs_code035]
    decide
  · exact Or.inr rfl

theorem holo_row_code035_index010 :
    HoloNaturalRow directData (35 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 35 10 2086 (sortPair 47 65) 1
  · change directData.holoMaps[35]!.pairNumbers[10]! = 2086
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 2086 (sortPair 47 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 65) 1 1 2 3 35
      masks047 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[10]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index011 :
    HoloNaturalRow directData (35 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 35 11 2202 (sortPair 55 57) 1
  · change directData.holoMaps[35]!.pairNumbers[11]! = 2202
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 2202 (sortPair 55 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 57) 3 3 0 1 35
      masks055 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[11]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index012 :
    HoloNaturalRow directData (35 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 35 12 2199 (sortPair 54 66) (-1)
  · change directData.holoMaps[35]!.pairNumbers[12]! = 2199
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 2199 (sortPair 54 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 66) 3 1 0 3 35
      masks054 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[12]! = (-1)
    rw [holo_signs_code035]
    decide
  · exact Or.inr rfl

theorem holo_row_code035_index013 :
    HoloNaturalRow directData (35 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 35 13 2220 (sortPair 56 64) (-1)
  · change directData.holoMaps[35]!.pairNumbers[13]! = 2220
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 2220 (sortPair 56 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 64) 1 3 2 1 35
      masks056 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[13]! = (-1)
    rw [holo_signs_code035]
    decide
  · exact Or.inr rfl

theorem holo_rows_code035 :
    ∀ i : Fin ((holoCoordinates directData).gram 35).dimension,
      HoloRowSound directData (35 : Fin 256) i := by
  apply holo_rows_of_natural directData 35 14 holo_dimension_code035
  intro j
  fin_cases j
  · exact holo_row_code035_index000
  · exact holo_row_code035_index001
  · exact holo_row_code035_index002
  · exact holo_row_code035_index003
  · exact holo_row_code035_index004
  · exact holo_row_code035_index005
  · exact holo_row_code035_index006
  · exact holo_row_code035_index007
  · exact holo_row_code035_index008
  · exact holo_row_code035_index009
  · exact holo_row_code035_index010
  · exact holo_row_code035_index011
  · exact holo_row_code035_index012
  · exact holo_row_code035_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
