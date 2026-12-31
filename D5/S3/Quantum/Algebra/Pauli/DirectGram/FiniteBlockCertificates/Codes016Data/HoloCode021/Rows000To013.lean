/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode021/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code021 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode021/Rows000To013.holo_rows_code021
   digest: Exact holo_rows_code021 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code021Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code021_index000 :
    HoloNaturalRow directData (21 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 21 0 51 (sortPair 0 51) 1
  · change directData.holoMaps[21]!.pairNumbers[0]! = 51
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 51 (sortPair 0 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 51) 0 0 5 1 21
      masks000 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[0]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index001 :
    HoloNaturalRow directData (21 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 21 1 305 (sortPair 4 47) 1
  · change directData.holoMaps[21]!.pairNumbers[1]! = 305
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 305 (sortPair 4 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 47) 4 0 1 1 21
      masks004 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[1]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index002 :
    HoloNaturalRow directData (21 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 21 2 368 (sortPair 5 48) 1
  · change directData.holoMaps[21]!.pairNumbers[2]! = 368
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 368 (sortPair 5 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 48) 12 0 9 1 21
      masks005 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[2]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index003 :
    HoloNaturalRow directData (21 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 21 3 430 (sortPair 6 49) 1
  · change directData.holoMaps[21]!.pairNumbers[3]! = 430
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 430 (sortPair 6 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 49) 12 8 9 9 21
      masks006 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[3]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index004 :
    HoloNaturalRow directData (21 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 21 4 491 (sortPair 7 50) 1
  · change directData.holoMaps[21]!.pairNumbers[4]! = 491
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 491 (sortPair 7 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 50) 4 8 1 9 21
      masks007 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[4]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index005 :
    HoloNaturalRow directData (21 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 21 5 1184 (sortPair 20 54) 1
  · change directData.holoMaps[21]!.pairNumbers[5]! = 1184
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1184 (sortPair 20 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 54) 6 0 3 1 21
      masks020 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[5]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index006 :
    HoloNaturalRow directData (21 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 21 6 1486 (sortPair 27 55) 1
  · change directData.holoMaps[21]!.pairNumbers[6]! = 1486
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1486 (sortPair 27 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 55) 6 2 3 3 21
      masks027 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[6]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index007 :
    HoloNaturalRow directData (21 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 21 7 1739 (sortPair 34 56) 1
  · change directData.holoMaps[21]!.pairNumbers[7]! = 1739
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1739 (sortPair 34 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 56) 4 2 1 3 21
      masks034 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[7]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index008 :
    HoloNaturalRow directData (21 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 21 8 553 (sortPair 8 53) 1
  · change directData.holoMaps[21]!.pairNumbers[8]! = 553
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 553 (sortPair 8 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 53) 4 4 1 5 21
      masks008 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[8]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index009 :
    HoloNaturalRow directData (21 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 21 9 778 (sortPair 12 52) 1
  · change directData.holoMaps[21]!.pairNumbers[9]! = 778
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 778 (sortPair 12 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 52) 0 4 5 5 21
      masks012 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[9]! = 1
    rw [holo_signs_code021]
    decide
  · exact Or.inl rfl

theorem holo_row_code021_index010 :
    HoloNaturalRow directData (21 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 21 10 1837 (sortPair 37 61) (-1)
  · change directData.holoMaps[21]!.pairNumbers[10]! = 1837
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1837 (sortPair 37 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 61) 1 0 4 1 21
      masks037 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[10]! = (-1)
    rw [holo_signs_code021]
    decide
  · exact Or.inr rfl

theorem holo_row_code021_index011 :
    HoloNaturalRow directData (21 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 21 11 1943 (sortPair 41 57) (-1)
  · change directData.holoMaps[21]!.pairNumbers[11]! = 1943
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1943 (sortPair 41 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 57) 5 0 0 1 21
      masks041 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[11]! = (-1)
    rw [holo_signs_code021]
    decide
  · exact Or.inr rfl

theorem holo_row_code021_index012 :
    HoloNaturalRow directData (21 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 21 12 1974 (sortPair 42 63) (-1)
  · change directData.holoMaps[21]!.pairNumbers[12]! = 1974
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1974 (sortPair 42 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 63) 5 4 0 5 21
      masks042 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[12]! = (-1)
    rw [holo_signs_code021]
    decide
  · exact Or.inr rfl

theorem holo_row_code021_index013 :
    HoloNaturalRow directData (21 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 21 13 1997 (sortPair 43 62) (-1)
  · change directData.holoMaps[21]!.pairNumbers[13]! = 1997
    rw [holo_numbers_code021]
    decide
  · exact row_decode_of_list_query directData 1997 (sortPair 43 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 62) 1 4 4 5 21
      masks043 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[21]!.signs[13]! = (-1)
    rw [holo_signs_code021]
    decide
  · exact Or.inr rfl

theorem holo_rows_code021 :
    ∀ i : Fin ((holoCoordinates directData).gram 21).dimension,
      HoloRowSound directData (21 : Fin 256) i := by
  apply holo_rows_of_natural directData 21 14 holo_dimension_code021
  intro j
  fin_cases j
  · exact holo_row_code021_index000
  · exact holo_row_code021_index001
  · exact holo_row_code021_index002
  · exact holo_row_code021_index003
  · exact holo_row_code021_index004
  · exact holo_row_code021_index005
  · exact holo_row_code021_index006
  · exact holo_row_code021_index007
  · exact holo_row_code021_index008
  · exact holo_row_code021_index009
  · exact holo_row_code021_index010
  · exact holo_row_code021_index011
  · exact holo_row_code021_index012
  · exact holo_row_code021_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
