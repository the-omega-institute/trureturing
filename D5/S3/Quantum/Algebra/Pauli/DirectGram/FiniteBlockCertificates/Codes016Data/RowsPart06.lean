/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart06.holo_row_code024_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code024_index000 :
    HoloNaturalRow directData (24 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 24 0 58 (sortPair 0 58) 1
  · change directData.holoMaps[24]!.pairNumbers[0]! = 58
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 58 (sortPair 0 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 58) 0 0 8 1 24
      masks000 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[0]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index001 :
    HoloNaturalRow directData (24 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 24 1 123 (sortPair 1 57) 1
  · change directData.holoMaps[24]!.pairNumbers[1]! = 123
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 123 (sortPair 1 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 57) 8 0 0 1 24
      masks001 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[1]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index002 :
    HoloNaturalRow directData (24 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 24 2 381 (sortPair 5 61) 1
  · change directData.holoMaps[24]!.pairNumbers[2]! = 381
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 381 (sortPair 5 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 61) 12 0 4 1 24
      masks005 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[2]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index003 :
    HoloNaturalRow directData (24 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 24 3 620 (sortPair 9 62) 1
  · change directData.holoMaps[24]!.pairNumbers[3]! = 620
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 620 (sortPair 9 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 62) 12 4 4 5 24
      masks009 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[3]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index004 :
    HoloNaturalRow directData (24 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 24 4 843 (sortPair 13 63) 1
  · change directData.holoMaps[24]!.pairNumbers[4]! = 843
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 843 (sortPair 13 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 63) 8 4 0 5 24
      masks013 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[4]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index005 :
    HoloNaturalRow directData (24 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 24 5 1050 (sortPair 17 64) 1
  · change directData.holoMaps[24]!.pairNumbers[5]! = 1050
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1050 (sortPair 17 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 64) 10 0 2 1 24
      masks017 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[5]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index006 :
    HoloNaturalRow directData (24 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 24 6 1373 (sortPair 24 65) 1
  · change directData.holoMaps[24]!.pairNumbers[6]! = 1373
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1373 (sortPair 24 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 65) 10 2 2 3 24
      masks024 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[6]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index007 :
    HoloNaturalRow directData (24 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 24 7 1647 (sortPair 31 66) 1
  · change directData.holoMaps[24]!.pairNumbers[7]! = 1647
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1647 (sortPair 31 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 66) 8 2 0 3 24
      masks031 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[7]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index008 :
    HoloNaturalRow directData (24 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 24 8 191 (sortPair 2 60) 1
  · change directData.holoMaps[24]!.pairNumbers[8]! = 191
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 191 (sortPair 2 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 60) 8 8 0 9 24
      masks002 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[8]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index009 :
    HoloNaturalRow directData (24 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 24 9 254 (sortPair 3 59) 1
  · change directData.holoMaps[24]!.pairNumbers[9]! = 254
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 254 (sortPair 3 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 59) 0 8 8 9 24
      masks003 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[9]! = 1
    rw [holo_signs_code024]
    decide
  · exact Or.inl rfl

theorem holo_row_code024_index010 :
    HoloNaturalRow directData (24 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 24 10 1852 (sortPair 38 47) (-1)
  · change directData.holoMaps[24]!.pairNumbers[10]! = 1852
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1852 (sortPair 38 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 47) 9 0 1 1 24
      masks038 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[10]! = (-1)
    rw [holo_signs_code024]
    decide
  · exact Or.inr rfl

theorem holo_row_code024_index011 :
    HoloNaturalRow directData (24 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 24 11 1824 (sortPair 37 48) (-1)
  · change directData.holoMaps[24]!.pairNumbers[11]! = 1824
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1824 (sortPair 37 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 48) 1 0 9 1 24
      masks037 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[11]! = (-1)
    rw [holo_signs_code024]
    decide
  · exact Or.inr rfl

theorem holo_row_code024_index012 :
    HoloNaturalRow directData (24 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 24 12 1909 (sortPair 40 49) (-1)
  · change directData.holoMaps[24]!.pairNumbers[12]! = 1909
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1909 (sortPair 40 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 49) 1 8 9 9 24
      masks040 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[12]! = (-1)
    rw [holo_signs_code024]
    decide
  · exact Or.inr rfl

theorem holo_row_code024_index013 :
    HoloNaturalRow directData (24 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 24 13 1883 (sortPair 39 50) (-1)
  · change directData.holoMaps[24]!.pairNumbers[13]! = 1883
    rw [holo_numbers_code024]
    decide
  · exact row_decode_of_list_query directData 1883 (sortPair 39 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 50) 9 8 1 9 24
      masks039 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[24]!.signs[13]! = (-1)
    rw [holo_signs_code024]
    decide
  · exact Or.inr rfl

theorem holo_rows_code024 :
    ∀ i : Fin ((holoCoordinates directData).gram 24).dimension,
      HoloRowSound directData (24 : Fin 256) i := by
  apply holo_rows_of_natural directData 24 14 holo_dimension_code024
  intro j
  fin_cases j
  · exact holo_row_code024_index000
  · exact holo_row_code024_index001
  · exact holo_row_code024_index002
  · exact holo_row_code024_index003
  · exact holo_row_code024_index004
  · exact holo_row_code024_index005
  · exact holo_row_code024_index006
  · exact holo_row_code024_index007
  · exact holo_row_code024_index008
  · exact holo_row_code024_index009
  · exact holo_row_code024_index010
  · exact holo_row_code024_index011
  · exact holo_row_code024_index012
  · exact holo_row_code024_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code024_index000 :
    MixedNaturalRow directData (24 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 24 0 58 (0,58) 1
  · change directData.mixedMaps[24]!.pairNumbers[0]! = 58
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,58) 0 0 8 1 24
      masks000 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[0]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index001 :
    MixedNaturalRow directData (24 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 24 1 124 (1,57) 1
  · change directData.mixedMaps[24]!.pairNumbers[1]! = 124
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,57) 8 0 0 1 24
      masks001 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[1]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index002 :
    MixedNaturalRow directData (24 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 24 2 396 (5,61) 1
  · change directData.mixedMaps[24]!.pairNumbers[2]! = 396
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,61) 12 0 4 1 24
      masks005 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[2]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index003 :
    MixedNaturalRow directData (24 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 24 3 665 (9,62) 1
  · change directData.mixedMaps[24]!.pairNumbers[3]! = 665
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,62) 12 4 4 5 24
      masks009 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[3]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index004 :
    MixedNaturalRow directData (24 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 24 4 934 (13,63) 1
  · change directData.mixedMaps[24]!.pairNumbers[4]! = 934
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,63) 8 4 0 5 24
      masks013 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[4]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index005 :
    MixedNaturalRow directData (24 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 24 5 1203 (17,64) 1
  · change directData.mixedMaps[24]!.pairNumbers[5]! = 1203
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,64) 10 0 2 1 24
      masks017 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[5]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index006 :
    MixedNaturalRow directData (24 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 24 6 1673 (24,65) 1
  · change directData.mixedMaps[24]!.pairNumbers[6]! = 1673
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,65) 10 2 2 3 24
      masks024 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[6]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index007 :
    MixedNaturalRow directData (24 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 24 7 2143 (31,66) 1
  · change directData.mixedMaps[24]!.pairNumbers[7]! = 2143
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,66) 8 2 0 3 24
      masks031 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[7]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index008 :
    MixedNaturalRow directData (24 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 24 8 194 (2,60) 1
  · change directData.mixedMaps[24]!.pairNumbers[8]! = 194
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,60) 8 8 0 9 24
      masks002 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[8]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index009 :
    MixedNaturalRow directData (24 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 24 9 260 (3,59) 1
  · change directData.mixedMaps[24]!.pairNumbers[9]! = 260
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,59) 0 8 8 9 24
      masks003 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[9]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index010 :
    MixedNaturalRow directData (24 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 24 10 3820 (57,1) 1
  · change directData.mixedMaps[24]!.pairNumbers[10]! = 3820
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,1) 0 1 8 0 24
      masks057 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[10]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index011 :
    MixedNaturalRow directData (24 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 24 11 4092 (61,5) 1
  · change directData.mixedMaps[24]!.pairNumbers[11]! = 4092
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,5) 4 1 12 0 24
      masks061 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[11]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index012 :
    MixedNaturalRow directData (24 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 24 12 4163 (62,9) 1
  · change directData.mixedMaps[24]!.pairNumbers[12]! = 4163
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,9) 4 5 12 4 24
      masks062 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[12]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index013 :
    MixedNaturalRow directData (24 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 24 13 4234 (63,13) 1
  · change directData.mixedMaps[24]!.pairNumbers[13]! = 4234
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,13) 0 5 8 4 24
      masks063 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[13]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index014 :
    MixedNaturalRow directData (24 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 24 14 4305 (64,17) 1
  · change directData.mixedMaps[24]!.pairNumbers[14]! = 4305
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,17) 2 1 10 0 24
      masks064 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[14]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index015 :
    MixedNaturalRow directData (24 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 24 15 4379 (65,24) 1
  · change directData.mixedMaps[24]!.pairNumbers[15]! = 4379
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,24) 2 3 10 2 24
      masks065 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[15]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index016 :
    MixedNaturalRow directData (24 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 24 16 4453 (66,31) 1
  · change directData.mixedMaps[24]!.pairNumbers[16]! = 4453
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,31) 0 3 8 2 24
      masks066 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[16]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index017 :
    MixedNaturalRow directData (24 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 24 17 3886 (58,0) 1
  · change directData.mixedMaps[24]!.pairNumbers[17]! = 3886
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,0) 8 1 0 0 24
      masks058 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[17]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index018 :
    MixedNaturalRow directData (24 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 24 18 3956 (59,3) 1
  · change directData.mixedMaps[24]!.pairNumbers[18]! = 3956
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,3) 8 9 0 8 24
      masks059 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[18]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index019 :
    MixedNaturalRow directData (24 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 24 19 4022 (60,2) 1
  · change directData.mixedMaps[24]!.pairNumbers[19]! = 4022
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,2) 0 9 8 8 24
      masks060 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[19]! = 1
    rw [mixed_signs_code024]
    decide
  · exact Or.inl rfl

theorem mixed_row_code024_index020 :
    MixedNaturalRow directData (24 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 24 20 3187 (47,38) (-1)
  · change directData.mixedMaps[24]!.pairNumbers[20]! = 3187
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,38) 1 1 9 0 24
      masks047 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[20]! = (-1)
    rw [mixed_signs_code024]
    decide
  · exact Or.inr rfl

theorem mixed_row_code024_index021 :
    MixedNaturalRow directData (24 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 24 21 3253 (48,37) (-1)
  · change directData.mixedMaps[24]!.pairNumbers[21]! = 3253
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,37) 9 1 1 0 24
      masks048 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[21]! = (-1)
    rw [mixed_signs_code024]
    decide
  · exact Or.inr rfl

theorem mixed_row_code024_index022 :
    MixedNaturalRow directData (24 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 24 22 3323 (49,40) (-1)
  · change directData.mixedMaps[24]!.pairNumbers[22]! = 3323
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,40) 9 9 1 8 24
      masks049 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[22]! = (-1)
    rw [mixed_signs_code024]
    decide
  · exact Or.inr rfl

theorem mixed_row_code024_index023 :
    MixedNaturalRow directData (24 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 24 23 3389 (50,39) (-1)
  · change directData.mixedMaps[24]!.pairNumbers[23]! = 3389
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,39) 1 9 9 8 24
      masks050 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[23]! = (-1)
    rw [mixed_signs_code024]
    decide
  · exact Or.inr rfl

theorem mixed_row_code024_index024 :
    MixedNaturalRow directData (24 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 24 24 2527 (37,48) (-1)
  · change directData.mixedMaps[24]!.pairNumbers[24]! = 2527
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,48) 1 0 9 1 24
      masks037 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[24]! = (-1)
    rw [mixed_signs_code024]
    decide
  · exact Or.inr rfl

theorem mixed_row_code024_index025 :
    MixedNaturalRow directData (24 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 24 25 2593 (38,47) (-1)
  · change directData.mixedMaps[24]!.pairNumbers[25]! = 2593
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,47) 9 0 1 1 24
      masks038 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[25]! = (-1)
    rw [mixed_signs_code024]
    decide
  · exact Or.inr rfl

theorem mixed_row_code024_index026 :
    MixedNaturalRow directData (24 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 24 26 2663 (39,50) (-1)
  · change directData.mixedMaps[24]!.pairNumbers[26]! = 2663
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,50) 9 8 1 9 24
      masks039 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[26]! = (-1)
    rw [mixed_signs_code024]
    decide
  · exact Or.inr rfl

theorem mixed_row_code024_index027 :
    MixedNaturalRow directData (24 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 24 27 2729 (40,49) (-1)
  · change directData.mixedMaps[24]!.pairNumbers[27]! = 2729
    rw [mixed_numbers_code024]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,49) 1 8 9 9 24
      masks040 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[24]!.signs[27]! = (-1)
    rw [mixed_signs_code024]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code024 :
    ∀ i : Fin ((mixedCoordinates directData).gram 24).dimension,
      MixedRowSound directData (24 : Fin 256) i := by
  apply mixed_rows_of_natural directData 24 28 mixed_dimension_code024
  intro j
  fin_cases j
  · exact mixed_row_code024_index000
  · exact mixed_row_code024_index001
  · exact mixed_row_code024_index002
  · exact mixed_row_code024_index003
  · exact mixed_row_code024_index004
  · exact mixed_row_code024_index005
  · exact mixed_row_code024_index006
  · exact mixed_row_code024_index007
  · exact mixed_row_code024_index008
  · exact mixed_row_code024_index009
  · exact mixed_row_code024_index010
  · exact mixed_row_code024_index011
  · exact mixed_row_code024_index012
  · exact mixed_row_code024_index013
  · exact mixed_row_code024_index014
  · exact mixed_row_code024_index015
  · exact mixed_row_code024_index016
  · exact mixed_row_code024_index017
  · exact mixed_row_code024_index018
  · exact mixed_row_code024_index019
  · exact mixed_row_code024_index020
  · exact mixed_row_code024_index021
  · exact mixed_row_code024_index022
  · exact mixed_row_code024_index023
  · exact mixed_row_code024_index024
  · exact mixed_row_code024_index025
  · exact mixed_row_code024_index026
  · exact mixed_row_code024_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
