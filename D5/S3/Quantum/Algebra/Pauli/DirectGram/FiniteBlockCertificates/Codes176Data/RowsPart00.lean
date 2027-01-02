/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart00.holo_row_code176_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code176_index000 :
    HoloNaturalRow directData (176 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 176 0 261 (sortPair 3 66) 1
  · change directData.holoMaps[176]!.pairNumbers[0]! = 261
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 261 (sortPair 3 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 66) 0 8 0 3 176
      masks003 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[0]! = 1
    rw [holo_signs_code176]
    decide
  · exact Or.inl rfl

theorem holo_row_code176_index001 :
    HoloNaturalRow directData (176 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 176 1 1605 (sortPair 30 60) 1
  · change directData.holoMaps[176]!.pairNumbers[1]! = 1605
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1605 (sortPair 30 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 60) 0 2 0 9 176
      masks030 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[1]! = 1
    rw [holo_signs_code176]
    decide
  · exact Or.inl rfl

theorem holo_row_code176_index002 :
    HoloNaturalRow directData (176 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 176 2 1707 (sortPair 33 57) 1
  · change directData.holoMaps[176]!.pairNumbers[2]! = 1707
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1707 (sortPair 33 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 57) 0 10 0 1 176
      masks033 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[2]! = 1
    rw [holo_signs_code176]
    decide
  · exact Or.inl rfl

theorem holo_row_code176_index003 :
    HoloNaturalRow directData (176 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 176 3 1674 (sortPair 32 58) (-1)
  · change directData.holoMaps[176]!.pairNumbers[3]! = 1674
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1674 (sortPair 32 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 58) 8 10 8 1 176
      masks032 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[3]! = (-1)
    rw [holo_signs_code176]
    decide
  · exact Or.inr rfl

theorem holo_row_code176_index004 :
    HoloNaturalRow directData (176 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 176 4 1640 (sortPair 31 59) (-1)
  · change directData.holoMaps[176]!.pairNumbers[4]! = 1640
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1640 (sortPair 31 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 59) 8 2 8 9 176
      masks031 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[4]! = (-1)
    rw [holo_signs_code176]
    decide
  · exact Or.inr rfl

theorem holo_row_code176_index005 :
    HoloNaturalRow directData (176 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 176 5 1455 (sortPair 26 64) (-1)
  · change directData.holoMaps[176]!.pairNumbers[5]! = 1455
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1455 (sortPair 26 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 64) 2 10 2 1 176
      masks026 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[5]! = (-1)
    rw [holo_signs_code176]
    decide
  · exact Or.inr rfl

theorem holo_row_code176_index006 :
    HoloNaturalRow directData (176 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 176 6 1148 (sortPair 19 65) (-1)
  · change directData.holoMaps[176]!.pairNumbers[6]! = 1148
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1148 (sortPair 19 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 65) 2 8 2 3 176
      masks019 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[6]! = (-1)
    rw [holo_signs_code176]
    decide
  · exact Or.inr rfl

theorem holo_row_code176_index007 :
    HoloNaturalRow directData (176 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 176 7 2051 (sortPair 46 50) (-1)
  · change directData.holoMaps[176]!.pairNumbers[7]! = 2051
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 2051 (sortPair 46 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 50) 1 2 1 9 176
      masks046 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[7]! = (-1)
    rw [holo_signs_code176]
    decide
  · exact Or.inr rfl

theorem holo_row_code176_index008 :
    HoloNaturalRow directData (176 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 176 8 1916 (sortPair 40 56) (-1)
  · change directData.holoMaps[176]!.pairNumbers[8]! = 1916
    rw [holo_numbers_code176]
    decide
  · exact row_decode_of_list_query directData 1916 (sortPair 40 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 56) 1 8 1 3 176
      masks040 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[176]!.signs[8]! = (-1)
    rw [holo_signs_code176]
    decide
  · exact Or.inr rfl

theorem holo_rows_code176 :
    ∀ i : Fin ((holoCoordinates directData).gram 176).dimension,
      HoloRowSound directData (176 : Fin 256) i := by
  apply holo_rows_of_natural directData 176 9 holo_dimension_code176
  intro j
  fin_cases j
  · exact holo_row_code176_index000
  · exact holo_row_code176_index001
  · exact holo_row_code176_index002
  · exact holo_row_code176_index003
  · exact holo_row_code176_index004
  · exact holo_row_code176_index005
  · exact holo_row_code176_index006
  · exact holo_row_code176_index007
  · exact holo_row_code176_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code176_index000 :
    MixedNaturalRow directData (176 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 176 0 267 (3,66) 1
  · change directData.mixedMaps[176]!.pairNumbers[0]! = 267
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,66) 0 8 0 3 176
      masks003 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[0]! = 1
    rw [mixed_signs_code176]
    decide
  · exact Or.inl rfl

theorem mixed_row_code176_index001 :
    MixedNaturalRow directData (176 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 176 1 2070 (30,60) 1
  · change directData.mixedMaps[176]!.pairNumbers[1]! = 2070
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,60) 0 2 0 9 176
      masks030 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[1]! = 1
    rw [mixed_signs_code176]
    decide
  · exact Or.inl rfl

theorem mixed_row_code176_index002 :
    MixedNaturalRow directData (176 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 176 2 2268 (33,57) 1
  · change directData.mixedMaps[176]!.pairNumbers[2]! = 2268
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,57) 0 10 0 1 176
      masks033 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[2]! = 1
    rw [mixed_signs_code176]
    decide
  · exact Or.inl rfl

theorem mixed_row_code176_index003 :
    MixedNaturalRow directData (176 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 176 3 2202 (32,58) (-1)
  · change directData.mixedMaps[176]!.pairNumbers[3]! = 2202
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,58) 8 10 8 1 176
      masks032 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[3]! = (-1)
    rw [mixed_signs_code176]
    decide
  · exact Or.inr rfl

theorem mixed_row_code176_index004 :
    MixedNaturalRow directData (176 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 176 4 2136 (31,59) (-1)
  · change directData.mixedMaps[176]!.pairNumbers[4]! = 2136
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,59) 8 2 8 9 176
      masks031 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[4]! = (-1)
    rw [mixed_signs_code176]
    decide
  · exact Or.inr rfl

theorem mixed_row_code176_index005 :
    MixedNaturalRow directData (176 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 176 5 1806 (26,64) (-1)
  · change directData.mixedMaps[176]!.pairNumbers[5]! = 1806
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,64) 2 10 2 1 176
      masks026 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[5]! = (-1)
    rw [mixed_signs_code176]
    decide
  · exact Or.inr rfl

theorem mixed_row_code176_index006 :
    MixedNaturalRow directData (176 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 176 6 1338 (19,65) (-1)
  · change directData.mixedMaps[176]!.pairNumbers[6]! = 1338
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,65) 2 8 2 3 176
      masks019 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[6]! = (-1)
    rw [mixed_signs_code176]
    decide
  · exact Or.inr rfl

theorem mixed_row_code176_index007 :
    MixedNaturalRow directData (176 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 176 7 3852 (57,33) 1
  · change directData.mixedMaps[176]!.pairNumbers[7]! = 3852
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,33) 0 1 0 10 176
      masks057 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[7]! = 1
    rw [mixed_signs_code176]
    decide
  · exact Or.inl rfl

theorem mixed_row_code176_index008 :
    MixedNaturalRow directData (176 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 176 8 4050 (60,30) 1
  · change directData.mixedMaps[176]!.pairNumbers[8]! = 4050
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,30) 0 9 0 2 176
      masks060 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[8]! = 1
    rw [mixed_signs_code176]
    decide
  · exact Or.inl rfl

theorem mixed_row_code176_index009 :
    MixedNaturalRow directData (176 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 176 9 3984 (59,31) (-1)
  · change directData.mixedMaps[176]!.pairNumbers[9]! = 3984
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,31) 8 9 8 2 176
      masks059 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[9]! = (-1)
    rw [mixed_signs_code176]
    decide
  · exact Or.inr rfl

theorem mixed_row_code176_index010 :
    MixedNaturalRow directData (176 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 176 10 3918 (58,32) (-1)
  · change directData.mixedMaps[176]!.pairNumbers[10]! = 3918
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,32) 8 1 8 10 176
      masks058 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[10]! = (-1)
    rw [mixed_signs_code176]
    decide
  · exact Or.inr rfl

theorem mixed_row_code176_index011 :
    MixedNaturalRow directData (176 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 176 11 4425 (66,3) 1
  · change directData.mixedMaps[176]!.pairNumbers[11]! = 4425
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,3) 0 3 0 8 176
      masks066 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[11]! = 1
    rw [mixed_signs_code176]
    decide
  · exact Or.inl rfl

theorem mixed_row_code176_index012 :
    MixedNaturalRow directData (176 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 176 12 4374 (65,19) (-1)
  · change directData.mixedMaps[176]!.pairNumbers[12]! = 4374
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,19) 2 3 2 8 176
      masks065 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[12]! = (-1)
    rw [mixed_signs_code176]
    decide
  · exact Or.inr rfl

theorem mixed_row_code176_index013 :
    MixedNaturalRow directData (176 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 176 13 4314 (64,26) (-1)
  · change directData.mixedMaps[176]!.pairNumbers[13]! = 4314
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,26) 2 1 2 10 176
      masks064 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[13]! = (-1)
    rw [mixed_signs_code176]
    decide
  · exact Or.inr rfl

theorem mixed_row_code176_index014 :
    MixedNaturalRow directData (176 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 176 14 3396 (50,46) (-1)
  · change directData.mixedMaps[176]!.pairNumbers[14]! = 3396
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,46) 1 9 1 2 176
      masks050 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[14]! = (-1)
    rw [mixed_signs_code176]
    decide
  · exact Or.inr rfl

theorem mixed_row_code176_index015 :
    MixedNaturalRow directData (176 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 176 15 3792 (56,40) (-1)
  · change directData.mixedMaps[176]!.pairNumbers[15]! = 3792
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,40) 1 3 1 8 176
      masks056 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[15]! = (-1)
    rw [mixed_signs_code176]
    decide
  · exact Or.inr rfl

theorem mixed_row_code176_index016 :
    MixedNaturalRow directData (176 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 176 16 2736 (40,56) (-1)
  · change directData.mixedMaps[176]!.pairNumbers[16]! = 2736
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,56) 1 8 1 3 176
      masks040 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[16]! = (-1)
    rw [mixed_signs_code176]
    decide
  · exact Or.inr rfl

theorem mixed_row_code176_index017 :
    MixedNaturalRow directData (176 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 176 17 3132 (46,50) (-1)
  · change directData.mixedMaps[176]!.pairNumbers[17]! = 3132
    rw [mixed_numbers_code176]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,50) 1 2 1 9 176
      masks046 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[176]!.signs[17]! = (-1)
    rw [mixed_signs_code176]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code176 :
    ∀ i : Fin ((mixedCoordinates directData).gram 176).dimension,
      MixedRowSound directData (176 : Fin 256) i := by
  apply mixed_rows_of_natural directData 176 18 mixed_dimension_code176
  intro j
  fin_cases j
  · exact mixed_row_code176_index000
  · exact mixed_row_code176_index001
  · exact mixed_row_code176_index002
  · exact mixed_row_code176_index003
  · exact mixed_row_code176_index004
  · exact mixed_row_code176_index005
  · exact mixed_row_code176_index006
  · exact mixed_row_code176_index007
  · exact mixed_row_code176_index008
  · exact mixed_row_code176_index009
  · exact mixed_row_code176_index010
  · exact mixed_row_code176_index011
  · exact mixed_row_code176_index012
  · exact mixed_row_code176_index013
  · exact mixed_row_code176_index014
  · exact mixed_row_code176_index015
  · exact mixed_row_code176_index016
  · exact mixed_row_code176_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
