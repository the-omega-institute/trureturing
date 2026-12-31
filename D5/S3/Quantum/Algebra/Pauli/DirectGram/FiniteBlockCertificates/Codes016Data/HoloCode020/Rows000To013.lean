/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode020/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code020 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode020/Rows000To013.holo_rows_code020
   digest: Exact holo_rows_code020 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code020Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code020_index000 :
    HoloNaturalRow directData (20 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 20 0 61 (sortPair 0 61) 1
  · change directData.holoMaps[20]!.pairNumbers[0]! = 61
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 61 (sortPair 0 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 61) 0 0 4 1 20
      masks000 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[0]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index001 :
    HoloNaturalRow directData (20 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 20 1 315 (sortPair 4 57) 1
  · change directData.holoMaps[20]!.pairNumbers[1]! = 315
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 315 (sortPair 4 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 57) 4 0 0 1 20
      masks004 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[1]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index002 :
    HoloNaturalRow directData (20 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 20 2 378 (sortPair 5 58) 1
  · change directData.holoMaps[20]!.pairNumbers[2]! = 378
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 378 (sortPair 5 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 58) 12 0 8 1 20
      masks005 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[2]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index003 :
    HoloNaturalRow directData (20 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 20 3 440 (sortPair 6 59) 1
  · change directData.holoMaps[20]!.pairNumbers[3]! = 440
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 440 (sortPair 6 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 59) 12 8 8 9 20
      masks006 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[3]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index004 :
    HoloNaturalRow directData (20 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 20 4 501 (sortPair 7 60) 1
  · change directData.holoMaps[20]!.pairNumbers[4]! = 501
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 501 (sortPair 7 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 60) 4 8 0 9 20
      masks007 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[4]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index005 :
    HoloNaturalRow directData (20 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 20 5 1194 (sortPair 20 64) 1
  · change directData.holoMaps[20]!.pairNumbers[5]! = 1194
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1194 (sortPair 20 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 64) 6 0 2 1 20
      masks020 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[5]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index006 :
    HoloNaturalRow directData (20 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 20 6 1496 (sortPair 27 65) 1
  · change directData.holoMaps[20]!.pairNumbers[6]! = 1496
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1496 (sortPair 27 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 65) 6 2 2 3 20
      masks027 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[6]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index007 :
    HoloNaturalRow directData (20 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 20 7 1749 (sortPair 34 66) 1
  · change directData.holoMaps[20]!.pairNumbers[7]! = 1749
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1749 (sortPair 34 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 66) 4 2 0 3 20
      masks034 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[7]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index008 :
    HoloNaturalRow directData (20 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 20 8 563 (sortPair 8 63) 1
  · change directData.holoMaps[20]!.pairNumbers[8]! = 563
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 563 (sortPair 8 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 63) 4 4 0 5 20
      masks008 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[8]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index009 :
    HoloNaturalRow directData (20 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 20 9 788 (sortPair 12 62) 1
  · change directData.holoMaps[20]!.pairNumbers[9]! = 788
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 788 (sortPair 12 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 62) 0 4 4 5 20
      masks012 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[9]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index010 :
    HoloNaturalRow directData (20 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 20 10 1933 (sortPair 41 47) (-1)
  · change directData.holoMaps[20]!.pairNumbers[10]! = 1933
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1933 (sortPair 41 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 47) 5 0 1 1 20
      masks041 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[10]! = (-1)
    rw [holo_signs_code020]
    decide
  · exact Or.inr rfl

theorem holo_row_code020_index011 :
    HoloNaturalRow directData (20 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 20 11 1827 (sortPair 37 51) (-1)
  · change directData.holoMaps[20]!.pairNumbers[11]! = 1827
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1827 (sortPair 37 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 51) 1 0 5 1 20
      masks037 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[11]! = (-1)
    rw [holo_signs_code020]
    decide
  · exact Or.inr rfl

theorem holo_row_code020_index012 :
    HoloNaturalRow directData (20 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 20 12 1987 (sortPair 43 52) (-1)
  · change directData.holoMaps[20]!.pairNumbers[12]! = 1987
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1987 (sortPair 43 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 52) 1 4 5 5 20
      masks043 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[12]! = (-1)
    rw [holo_signs_code020]
    decide
  · exact Or.inr rfl

theorem holo_row_code020_index013 :
    HoloNaturalRow directData (20 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 20 13 1964 (sortPair 42 53) (-1)
  · change directData.holoMaps[20]!.pairNumbers[13]! = 1964
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1964 (sortPair 42 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 53) 5 4 1 5 20
      masks042 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[13]! = (-1)
    rw [holo_signs_code020]
    decide
  · exact Or.inr rfl

theorem holo_rows_code020 :
    ∀ i : Fin ((holoCoordinates directData).gram 20).dimension,
      HoloRowSound directData (20 : Fin 256) i := by
  apply holo_rows_of_natural directData 20 14 holo_dimension_code020
  intro j
  fin_cases j
  · exact holo_row_code020_index000
  · exact holo_row_code020_index001
  · exact holo_row_code020_index002
  · exact holo_row_code020_index003
  · exact holo_row_code020_index004
  · exact holo_row_code020_index005
  · exact holo_row_code020_index006
  · exact holo_row_code020_index007
  · exact holo_row_code020_index008
  · exact holo_row_code020_index009
  · exact holo_row_code020_index010
  · exact holo_row_code020_index011
  · exact holo_row_code020_index012
  · exact holo_row_code020_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
