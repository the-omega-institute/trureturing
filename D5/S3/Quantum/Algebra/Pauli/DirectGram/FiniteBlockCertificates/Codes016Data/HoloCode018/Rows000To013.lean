/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode018/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code018 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode018/Rows000To013.holo_rows_code018
   digest: Exact holo_rows_code018 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code018Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code018_index000 :
    HoloNaturalRow directData (18 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 18 0 64 (sortPair 0 64) 1
  · change directData.holoMaps[18]!.pairNumbers[0]! = 64
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 64 (sortPair 0 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 64) 0 0 2 1 18
      masks000 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[0]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index001 :
    HoloNaturalRow directData (18 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 18 1 993 (sortPair 16 57) 1
  · change directData.holoMaps[18]!.pairNumbers[1]! = 993
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 993 (sortPair 16 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 57) 2 0 0 1 18
      masks016 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[1]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index002 :
    HoloNaturalRow directData (18 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 18 2 1044 (sortPair 17 58) 1
  · change directData.holoMaps[18]!.pairNumbers[2]! = 1044
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1044 (sortPair 17 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 58) 10 0 8 1 18
      masks017 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[2]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index003 :
    HoloNaturalRow directData (18 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 18 3 1094 (sortPair 18 59) 1
  · change directData.holoMaps[18]!.pairNumbers[3]! = 1094
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1094 (sortPair 18 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 59) 10 8 8 9 18
      masks018 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[3]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index004 :
    HoloNaturalRow directData (18 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 18 4 1143 (sortPair 19 60) 1
  · change directData.holoMaps[18]!.pairNumbers[4]! = 1143
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1143 (sortPair 19 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 60) 2 8 0 9 18
      masks019 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[4]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index005 :
    HoloNaturalRow directData (18 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 18 5 1191 (sortPair 20 61) 1
  · change directData.holoMaps[18]!.pairNumbers[5]! = 1191
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1191 (sortPair 20 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 61) 6 0 4 1 18
      masks020 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[5]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index006 :
    HoloNaturalRow directData (18 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 18 6 1238 (sortPair 21 62) 1
  · change directData.holoMaps[18]!.pairNumbers[6]! = 1238
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1238 (sortPair 21 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 62) 6 4 4 5 18
      masks021 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[6]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index007 :
    HoloNaturalRow directData (18 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 18 7 1284 (sortPair 22 63) 1
  · change directData.holoMaps[18]!.pairNumbers[7]! = 1284
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1284 (sortPair 22 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 63) 2 4 0 5 18
      masks022 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[7]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index008 :
    HoloNaturalRow directData (18 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 18 8 1331 (sortPair 23 66) 1
  · change directData.holoMaps[18]!.pairNumbers[8]! = 1331
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1331 (sortPair 23 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 66) 2 2 0 3 18
      masks023 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[8]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index009 :
    HoloNaturalRow directData (18 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 18 9 1610 (sortPair 30 65) 1
  · change directData.holoMaps[18]!.pairNumbers[9]! = 1610
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1610 (sortPair 30 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 65) 0 2 2 3 18
      masks030 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[9]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index010 :
    HoloNaturalRow directData (18 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 18 10 2005 (sortPair 44 47) (-1)
  · change directData.holoMaps[18]!.pairNumbers[10]! = 2005
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 2005 (sortPair 44 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 47) 3 0 1 1 18
      masks044 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[10]! = (-1)
    rw [holo_signs_code018]
    decide
  · exact Or.inr rfl

theorem holo_row_code018_index011 :
    HoloNaturalRow directData (18 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 18 11 1830 (sortPair 37 54) (-1)
  · change directData.holoMaps[18]!.pairNumbers[11]! = 1830
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1830 (sortPair 37 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 54) 1 0 3 1 18
      masks037 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[11]! = (-1)
    rw [holo_signs_code018]
    decide
  · exact Or.inr rfl

theorem holo_row_code018_index012 :
    HoloNaturalRow directData (18 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 18 12 2056 (sortPair 46 55) (-1)
  · change directData.holoMaps[18]!.pairNumbers[12]! = 2056
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 2056 (sortPair 46 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 55) 1 2 3 3 18
      masks046 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[12]! = (-1)
    rw [holo_signs_code018]
    decide
  · exact Or.inr rfl

theorem holo_row_code018_index013 :
    HoloNaturalRow directData (18 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 18 13 2036 (sortPair 45 56) (-1)
  · change directData.holoMaps[18]!.pairNumbers[13]! = 2036
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 2036 (sortPair 45 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 56) 3 2 1 3 18
      masks045 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[13]! = (-1)
    rw [holo_signs_code018]
    decide
  · exact Or.inr rfl

theorem holo_rows_code018 :
    ∀ i : Fin ((holoCoordinates directData).gram 18).dimension,
      HoloRowSound directData (18 : Fin 256) i := by
  apply holo_rows_of_natural directData 18 14 holo_dimension_code018
  intro j
  fin_cases j
  · exact holo_row_code018_index000
  · exact holo_row_code018_index001
  · exact holo_row_code018_index002
  · exact holo_row_code018_index003
  · exact holo_row_code018_index004
  · exact holo_row_code018_index005
  · exact holo_row_code018_index006
  · exact holo_row_code018_index007
  · exact holo_row_code018_index008
  · exact holo_row_code018_index009
  · exact holo_row_code018_index010
  · exact holo_row_code018_index011
  · exact holo_row_code018_index012
  · exact holo_row_code018_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
