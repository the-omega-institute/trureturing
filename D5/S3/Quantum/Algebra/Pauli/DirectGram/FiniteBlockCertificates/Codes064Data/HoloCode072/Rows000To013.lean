/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode072/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code072 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode072/Rows000To013.holo_rows_code072
   digest: Exact holo_rows_code072 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code072Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code072_index000 :
    HoloNaturalRow directData (72 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 72 0 13 (sortPair 0 13) 1
  · change directData.holoMaps[72]!.pairNumbers[0]! = 13
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 13 (sortPair 0 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 13) 0 0 8 4 72
      masks000 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[0]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index001 :
    HoloNaturalRow directData (72 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 72 1 78 (sortPair 1 12) 1
  · change directData.holoMaps[72]!.pairNumbers[1]! = 78
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 78 (sortPair 1 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 12) 8 0 0 4 72
      masks001 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[1]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index002 :
    HoloNaturalRow directData (72 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 72 2 1008 (sortPair 17 22) 1
  · change directData.holoMaps[72]!.pairNumbers[2]! = 1008
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 1008 (sortPair 17 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 22) 10 0 2 4 72
      masks017 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[2]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index003 :
    HoloNaturalRow directData (72 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 72 3 1337 (sortPair 24 29) 1
  · change directData.holoMaps[72]!.pairNumbers[3]! = 1337
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 1337 (sortPair 24 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 29) 10 2 2 6 72
      masks024 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[3]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index004 :
    HoloNaturalRow directData (72 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 72 4 1617 (sortPair 31 36) 1
  · change directData.holoMaps[72]!.pairNumbers[4]! = 1617
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 1617 (sortPair 31 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 36) 8 2 0 6 72
      masks031 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[4]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index005 :
    HoloNaturalRow directData (72 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 72 5 1848 (sortPair 38 43) 1
  · change directData.holoMaps[72]!.pairNumbers[5]! = 1848
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 1848 (sortPair 38 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 43) 9 0 1 4 72
      masks038 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[5]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index006 :
    HoloNaturalRow directData (72 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 72 6 2093 (sortPair 48 53) 1
  · change directData.holoMaps[72]!.pairNumbers[6]! = 2093
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 2093 (sortPair 48 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 53) 9 1 1 5 72
      masks048 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[6]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index007 :
    HoloNaturalRow directData (72 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 72 7 2238 (sortPair 58 63) 1
  · change directData.holoMaps[72]!.pairNumbers[7]! = 2238
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 2238 (sortPair 58 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 58 63) 8 1 0 5 72
      masks058 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[7]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index008 :
    HoloNaturalRow directData (72 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 72 8 146 (sortPair 2 15) 1
  · change directData.holoMaps[72]!.pairNumbers[8]! = 146
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 146 (sortPair 2 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 15) 8 8 0 12 72
      masks002 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[8]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index009 :
    HoloNaturalRow directData (72 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 72 9 209 (sortPair 3 14) 1
  · change directData.holoMaps[72]!.pairNumbers[9]! = 209
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 209 (sortPair 3 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 14) 0 8 8 12 72
      masks003 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[9]! = 1
    rw [holo_signs_code072]
    decide
  · exact Or.inl rfl

theorem holo_row_code072_index010 :
    HoloNaturalRow directData (72 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 72 10 328 (sortPair 5 8) (-1)
  · change directData.holoMaps[72]!.pairNumbers[10]! = 328
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 328 (sortPair 5 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 8) 12 0 4 4 72
      masks005 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[10]! = (-1)
    rw [holo_signs_code072]
    decide
  · exact Or.inr rfl

theorem holo_row_code072_index011 :
    HoloNaturalRow directData (72 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 72 11 267 (sortPair 4 9) (-1)
  · change directData.holoMaps[72]!.pairNumbers[11]! = 267
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 267 (sortPair 4 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 9) 4 0 12 4 72
      masks004 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[11]! = (-1)
    rw [holo_signs_code072]
    decide
  · exact Or.inr rfl

theorem holo_row_code072_index012 :
    HoloNaturalRow directData (72 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 72 12 451 (sortPair 7 10) (-1)
  · change directData.holoMaps[72]!.pairNumbers[12]! = 451
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 451 (sortPair 7 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 10) 4 8 12 12 72
      masks007 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[12]! = (-1)
    rw [holo_signs_code072]
    decide
  · exact Or.inr rfl

theorem holo_row_code072_index013 :
    HoloNaturalRow directData (72 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 72 13 392 (sortPair 6 11) (-1)
  · change directData.holoMaps[72]!.pairNumbers[13]! = 392
    rw [holo_numbers_code072]
    decide
  · exact row_decode_of_list_query directData 392 (sortPair 6 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 11) 12 8 4 12 72
      masks006 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[72]!.signs[13]! = (-1)
    rw [holo_signs_code072]
    decide
  · exact Or.inr rfl

theorem holo_rows_code072 :
    ∀ i : Fin ((holoCoordinates directData).gram 72).dimension,
      HoloRowSound directData (72 : Fin 256) i := by
  apply holo_rows_of_natural directData 72 14 holo_dimension_code072
  intro j
  fin_cases j
  · exact holo_row_code072_index000
  · exact holo_row_code072_index001
  · exact holo_row_code072_index002
  · exact holo_row_code072_index003
  · exact holo_row_code072_index004
  · exact holo_row_code072_index005
  · exact holo_row_code072_index006
  · exact holo_row_code072_index007
  · exact holo_row_code072_index008
  · exact holo_row_code072_index009
  · exact holo_row_code072_index010
  · exact holo_row_code072_index011
  · exact holo_row_code072_index012
  · exact holo_row_code072_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
