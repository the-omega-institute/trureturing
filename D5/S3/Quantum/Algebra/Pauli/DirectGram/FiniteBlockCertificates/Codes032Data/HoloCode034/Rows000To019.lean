/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode034/Rows000To019
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code034 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode034/Rows000To019.holo_rows_code034
   digest: Exact holo_rows_code034 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code034Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code034_index000 :
    HoloNaturalRow directData (34 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 34 0 23 (sortPair 0 23) 1
  · change directData.holoMaps[34]!.pairNumbers[0]! = 23
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 23 (sortPair 0 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 23) 0 0 2 2 34
      masks000 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[0]! = 1
    rw [holo_signs_code034]
    decide
  · exact Or.inl rfl

theorem holo_row_code034_index001 :
    HoloNaturalRow directData (34 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 34 1 90 (sortPair 1 24) 1
  · change directData.holoMaps[34]!.pairNumbers[1]! = 90
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 90 (sortPair 1 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 24) 8 0 10 2 34
      masks001 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[1]! = 1
    rw [holo_signs_code034]
    decide
  · exact Or.inl rfl

theorem holo_row_code034_index002 :
    HoloNaturalRow directData (34 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 34 2 156 (sortPair 2 25) 1
  · change directData.holoMaps[34]!.pairNumbers[2]! = 156
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 156 (sortPair 2 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 25) 8 8 10 10 34
      masks002 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[2]! = 1
    rw [holo_signs_code034]
    decide
  · exact Or.inl rfl

theorem holo_row_code034_index003 :
    HoloNaturalRow directData (34 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 34 3 221 (sortPair 3 26) 1
  · change directData.holoMaps[34]!.pairNumbers[3]! = 221
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 221 (sortPair 3 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 26) 0 8 2 10 34
      masks003 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[3]! = 1
    rw [holo_signs_code034]
    decide
  · exact Or.inl rfl

theorem holo_row_code034_index004 :
    HoloNaturalRow directData (34 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 34 4 285 (sortPair 4 27) 1
  · change directData.holoMaps[34]!.pairNumbers[4]! = 285
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 285 (sortPair 4 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 27) 4 0 6 2 34
      masks004 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[4]! = 1
    rw [holo_signs_code034]
    decide
  · exact Or.inl rfl

theorem holo_row_code034_index005 :
    HoloNaturalRow directData (34 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 34 5 528 (sortPair 8 28) 1
  · change directData.holoMaps[34]!.pairNumbers[5]! = 528
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 528 (sortPair 8 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 28) 4 4 6 6 34
      masks008 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[5]! = 1
    rw [holo_signs_code034]
    decide
  · exact Or.inl rfl

theorem holo_row_code034_index006 :
    HoloNaturalRow directData (34 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 34 6 755 (sortPair 12 29) 1
  · change directData.holoMaps[34]!.pairNumbers[6]! = 755
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 755 (sortPair 12 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 29) 0 4 2 6 34
      masks012 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[6]! = 1
    rw [holo_signs_code034]
    decide
  · exact Or.inl rfl

theorem holo_row_code034_index007 :
    HoloNaturalRow directData (34 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 34 7 1821 (sortPair 37 45) 1
  · change directData.holoMaps[34]!.pairNumbers[7]! = 1821
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 1821 (sortPair 37 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 45) 1 0 3 2 34
      masks037 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[7]! = 1
    rw [holo_signs_code034]
    decide
  · exact Or.inl rfl

theorem holo_row_code034_index008 :
    HoloNaturalRow directData (34 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 34 8 2076 (sortPair 47 55) 1
  · change directData.holoMaps[34]!.pairNumbers[8]! = 2076
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 2076 (sortPair 47 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 55) 1 1 3 3 34
      masks047 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[8]! = 1
    rw [holo_signs_code034]
    decide
  · exact Or.inl rfl

theorem holo_row_code034_index009 :
    HoloNaturalRow directData (34 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 34 9 2231 (sortPair 57 65) 1
  · change directData.holoMaps[34]!.pairNumbers[9]! = 2231
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 2231 (sortPair 57 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 57 65) 0 1 2 3 34
      masks057 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[9]! = 1
    rw [holo_signs_code034]
    decide
  · exact Or.inl rfl

theorem holo_row_code034_index010 :
    HoloNaturalRow directData (34 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 34 10 966 (sortPair 16 30) (-1)
  · change directData.holoMaps[34]!.pairNumbers[10]! = 966
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 966 (sortPair 16 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 30) 2 0 0 2 34
      masks016 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[10]! = (-1)
    rw [holo_signs_code034]
    decide
  · exact Or.inr rfl

theorem holo_row_code034_index011 :
    HoloNaturalRow directData (34 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 34 11 1017 (sortPair 17 31) (-1)
  · change directData.holoMaps[34]!.pairNumbers[11]! = 1017
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 1017 (sortPair 17 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 31) 10 0 8 2 34
      masks017 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[11]! = (-1)
    rw [holo_signs_code034]
    decide
  · exact Or.inr rfl

theorem holo_row_code034_index012 :
    HoloNaturalRow directData (34 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 34 12 1067 (sortPair 18 32) (-1)
  · change directData.holoMaps[34]!.pairNumbers[12]! = 1067
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 1067 (sortPair 18 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 32) 10 8 8 10 34
      masks018 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[12]! = (-1)
    rw [holo_signs_code034]
    decide
  · exact Or.inr rfl

theorem holo_row_code034_index013 :
    HoloNaturalRow directData (34 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 34 13 1116 (sortPair 19 33) (-1)
  · change directData.holoMaps[34]!.pairNumbers[13]! = 1116
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 1116 (sortPair 19 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 33) 2 8 0 10 34
      masks019 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[13]! = (-1)
    rw [holo_signs_code034]
    decide
  · exact Or.inr rfl

theorem holo_row_code034_index014 :
    HoloNaturalRow directData (34 : Fin 256) 14 := by
  apply holo_natural_row_of_queries directData 34 14 1164 (sortPair 20 34) (-1)
  · change directData.holoMaps[34]!.pairNumbers[14]! = 1164
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 1164 (sortPair 20 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 34) 6 0 4 2 34
      masks020 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[14]! = (-1)
    rw [holo_signs_code034]
    decide
  · exact Or.inr rfl

theorem holo_row_code034_index015 :
    HoloNaturalRow directData (34 : Fin 256) 15 := by
  apply holo_natural_row_of_queries directData 34 15 1211 (sortPair 21 35) (-1)
  · change directData.holoMaps[34]!.pairNumbers[15]! = 1211
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 1211 (sortPair 21 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 35) 6 4 4 6 34
      masks021 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[15]! = (-1)
    rw [holo_signs_code034]
    decide
  · exact Or.inr rfl

theorem holo_row_code034_index016 :
    HoloNaturalRow directData (34 : Fin 256) 16 := by
  apply holo_natural_row_of_queries directData 34 16 1257 (sortPair 22 36) (-1)
  · change directData.holoMaps[34]!.pairNumbers[16]! = 1257
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 1257 (sortPair 22 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 36) 2 4 0 6 34
      masks022 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[16]! = (-1)
    rw [holo_signs_code034]
    decide
  · exact Or.inr rfl

theorem holo_row_code034_index017 :
    HoloNaturalRow directData (34 : Fin 256) 17 := by
  apply holo_natural_row_of_queries directData 34 17 2004 (sortPair 44 46) (-1)
  · change directData.holoMaps[34]!.pairNumbers[17]! = 2004
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 2004 (sortPair 44 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 46) 3 0 1 2 34
      masks044 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[17]! = (-1)
    rw [holo_signs_code034]
    decide
  · exact Or.inr rfl

theorem holo_row_code034_index018 :
    HoloNaturalRow directData (34 : Fin 256) 18 := by
  apply holo_natural_row_of_queries directData 34 18 2189 (sortPair 54 56) (-1)
  · change directData.holoMaps[34]!.pairNumbers[18]! = 2189
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 2189 (sortPair 54 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 56) 3 1 1 3 34
      masks054 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[18]! = (-1)
    rw [holo_signs_code034]
    decide
  · exact Or.inr rfl

theorem holo_row_code034_index019 :
    HoloNaturalRow directData (34 : Fin 256) 19 := by
  apply holo_natural_row_of_queries directData 34 19 2274 (sortPair 64 66) (-1)
  · change directData.holoMaps[34]!.pairNumbers[19]! = 2274
    rw [holo_numbers_code034]
    decide
  · exact row_decode_of_list_query directData 2274 (sortPair 64 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 64 66) 2 1 0 3 34
      masks064 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[34]!.signs[19]! = (-1)
    rw [holo_signs_code034]
    decide
  · exact Or.inr rfl

theorem holo_rows_code034 :
    ∀ i : Fin ((holoCoordinates directData).gram 34).dimension,
      HoloRowSound directData (34 : Fin 256) i := by
  apply holo_rows_of_natural directData 34 20 holo_dimension_code034
  intro j
  fin_cases j
  · exact holo_row_code034_index000
  · exact holo_row_code034_index001
  · exact holo_row_code034_index002
  · exact holo_row_code034_index003
  · exact holo_row_code034_index004
  · exact holo_row_code034_index005
  · exact holo_row_code034_index006
  · exact holo_row_code034_index007
  · exact holo_row_code034_index008
  · exact holo_row_code034_index009
  · exact holo_row_code034_index010
  · exact holo_row_code034_index011
  · exact holo_row_code034_index012
  · exact holo_row_code034_index013
  · exact holo_row_code034_index014
  · exact holo_row_code034_index015
  · exact holo_row_code034_index016
  · exact holo_row_code034_index017
  · exact holo_row_code034_index018
  · exact holo_row_code034_index019

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
