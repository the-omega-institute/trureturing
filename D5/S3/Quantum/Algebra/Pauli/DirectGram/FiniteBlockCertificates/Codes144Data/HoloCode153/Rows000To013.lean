/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode153/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code153 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode153/Rows000To013.holo_rows_code153
   digest: Exact holo_rows_code153 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code153Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code153_index000 :
    HoloNaturalRow directData (153 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 153 0 49 (sortPair 0 49) 1
  · change directData.holoMaps[153]!.pairNumbers[0]! = 49
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 49 (sortPair 0 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 49) 0 0 9 9 153
      masks000 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[0]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index001 :
    HoloNaturalRow directData (153 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 153 1 178 (sortPair 2 47) 1
  · change directData.holoMaps[153]!.pairNumbers[1]! = 178
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 178 (sortPair 2 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 47) 8 8 1 1 153
      masks002 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[1]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index002 :
    HoloNaturalRow directData (153 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 153 2 432 (sortPair 6 51) 1
  · change directData.holoMaps[153]!.pairNumbers[2]! = 432
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 432 (sortPair 6 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 51) 12 8 5 1 153
      masks006 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[2]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index003 :
    HoloNaturalRow directData (153 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 153 3 667 (sortPair 10 52) 1
  · change directData.holoMaps[153]!.pairNumbers[3]! = 667
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 667 (sortPair 10 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 52) 12 12 5 5 153
      masks010 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[3]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index004 :
    HoloNaturalRow directData (153 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 153 4 886 (sortPair 14 53) 1
  · change directData.holoMaps[153]!.pairNumbers[4]! = 886
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 886 (sortPair 14 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 53) 8 12 1 5 153
      masks014 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[4]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index005 :
    HoloNaturalRow directData (153 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 153 5 1089 (sortPair 18 54) 1
  · change directData.holoMaps[153]!.pairNumbers[5]! = 1089
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1089 (sortPair 18 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 54) 10 8 3 1 153
      masks018 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[5]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index006 :
    HoloNaturalRow directData (153 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 153 6 1405 (sortPair 25 55) 1
  · change directData.holoMaps[153]!.pairNumbers[6]! = 1405
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1405 (sortPair 25 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 55) 10 10 3 3 153
      masks025 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[6]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index007 :
    HoloNaturalRow directData (153 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 153 7 1672 (sortPair 32 56) 1
  · change directData.holoMaps[153]!.pairNumbers[7]! = 1672
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1672 (sortPair 32 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 56) 8 10 1 3 153
      masks032 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[7]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index008 :
    HoloNaturalRow directData (153 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 153 8 116 (sortPair 1 50) (-1)
  · change directData.holoMaps[153]!.pairNumbers[8]! = 116
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 116 (sortPair 1 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 50) 8 0 1 9 153
      masks001 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[8]! = (-1)
    rw [holo_signs_code153]
    decide
  · exact Or.inr rfl

theorem holo_row_code153_index009 :
    HoloNaturalRow directData (153 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 153 9 243 (sortPair 3 48) (-1)
  · change directData.holoMaps[153]!.pairNumbers[9]! = 243
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 243 (sortPair 3 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 48) 0 8 9 1 153
      masks003 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[9]! = (-1)
    rw [holo_signs_code153]
    decide
  · exact Or.inr rfl

theorem holo_row_code153_index010 :
    HoloNaturalRow directData (153 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 153 10 1835 (sortPair 37 59) (-1)
  · change directData.holoMaps[153]!.pairNumbers[10]! = 1835
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1835 (sortPair 37 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 59) 1 0 8 9 153
      masks037 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[10]! = (-1)
    rw [holo_signs_code153]
    decide
  · exact Or.inr rfl

theorem holo_row_code153_index011 :
    HoloNaturalRow directData (153 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 153 11 1890 (sortPair 39 57) (-1)
  · change directData.holoMaps[153]!.pairNumbers[11]! = 1890
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1890 (sortPair 39 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 57) 9 8 0 1 153
      masks039 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[11]! = (-1)
    rw [holo_signs_code153]
    decide
  · exact Or.inr rfl

theorem holo_row_code153_index012 :
    HoloNaturalRow directData (153 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 153 12 1865 (sortPair 38 60) 1
  · change directData.holoMaps[153]!.pairNumbers[12]! = 1865
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1865 (sortPair 38 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 60) 9 0 0 9 153
      masks038 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[12]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_row_code153_index013 :
    HoloNaturalRow directData (153 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 153 13 1918 (sortPair 40 58) 1
  · change directData.holoMaps[153]!.pairNumbers[13]! = 1918
    rw [holo_numbers_code153]
    decide
  · exact row_decode_of_list_query directData 1918 (sortPair 40 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 58) 1 8 8 1 153
      masks040 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[153]!.signs[13]! = 1
    rw [holo_signs_code153]
    decide
  · exact Or.inl rfl

theorem holo_rows_code153 :
    ∀ i : Fin ((holoCoordinates directData).gram 153).dimension,
      HoloRowSound directData (153 : Fin 256) i := by
  apply holo_rows_of_natural directData 153 14 holo_dimension_code153
  intro j
  fin_cases j
  · exact holo_row_code153_index000
  · exact holo_row_code153_index001
  · exact holo_row_code153_index002
  · exact holo_row_code153_index003
  · exact holo_row_code153_index004
  · exact holo_row_code153_index005
  · exact holo_row_code153_index006
  · exact holo_row_code153_index007
  · exact holo_row_code153_index008
  · exact holo_row_code153_index009
  · exact holo_row_code153_index010
  · exact holo_row_code153_index011
  · exact holo_row_code153_index012
  · exact holo_row_code153_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
