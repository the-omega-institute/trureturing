/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart10
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart10.holo_row_code186_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code186_index000 :
    HoloNaturalRow directData (186 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 186 0 196 (sortPair 2 65) 1
  · change directData.holoMaps[186]!.pairNumbers[0]! = 196
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 196 (sortPair 2 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 65) 8 8 2 3 186
      masks002 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[0]! = 1
    rw [holo_signs_code186]
    decide
  · exact Or.inl rfl

theorem holo_row_code186_index001 :
    HoloNaturalRow directData (186 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 186 1 1324 (sortPair 23 59) 1
  · change directData.holoMaps[186]!.pairNumbers[1]! = 1324
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1324 (sortPair 23 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 59) 2 2 8 9 186
      masks023 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[1]! = 1
    rw [holo_signs_code186]
    decide
  · exact Or.inl rfl

theorem holo_row_code186_index002 :
    HoloNaturalRow directData (186 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 186 2 1407 (sortPair 25 57) 1
  · change directData.holoMaps[186]!.pairNumbers[2]! = 1407
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1407 (sortPair 25 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 57) 10 10 0 1 186
      masks025 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[2]! = 1
    rw [holo_signs_code186]
    decide
  · exact Or.inl rfl

theorem holo_row_code186_index003 :
    HoloNaturalRow directData (186 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 186 3 1368 (sortPair 24 60) (-1)
  · change directData.holoMaps[186]!.pairNumbers[3]! = 1368
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1368 (sortPair 24 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 60) 10 2 0 9 186
      masks024 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[3]! = (-1)
    rw [holo_signs_code186]
    decide
  · exact Or.inr rfl

theorem holo_row_code186_index004 :
    HoloNaturalRow directData (186 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 186 4 1449 (sortPair 26 58) (-1)
  · change directData.holoMaps[186]!.pairNumbers[4]! = 1449
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1449 (sortPair 26 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 58) 2 10 8 1 186
      masks026 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[4]! = (-1)
    rw [holo_signs_code186]
    decide
  · exact Or.inr rfl

theorem holo_row_code186_index005 :
    HoloNaturalRow directData (186 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 186 5 1101 (sortPair 18 66) (-1)
  · change directData.holoMaps[186]!.pairNumbers[5]! = 1101
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1101 (sortPair 18 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 66) 10 8 0 3 186
      masks018 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[5]! = (-1)
    rw [holo_signs_code186]
    decide
  · exact Or.inr rfl

theorem holo_row_code186_index006 :
    HoloNaturalRow directData (186 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 186 6 1680 (sortPair 32 64) (-1)
  · change directData.holoMaps[186]!.pairNumbers[6]! = 1680
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1680 (sortPair 32 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 64) 8 10 2 1 186
      masks032 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[6]! = (-1)
    rw [holo_signs_code186]
    decide
  · exact Or.inr rfl

theorem holo_row_code186_index007 :
    HoloNaturalRow directData (186 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 186 7 2029 (sortPair 45 49) (-1)
  · change directData.holoMaps[186]!.pairNumbers[7]! = 2029
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 2029 (sortPair 45 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 49) 3 2 9 9 186
      masks045 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[7]! = (-1)
    rw [holo_signs_code186]
    decide
  · exact Or.inr rfl

theorem holo_row_code186_index008 :
    HoloNaturalRow directData (186 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 186 8 1888 (sortPair 39 55) (-1)
  · change directData.holoMaps[186]!.pairNumbers[8]! = 1888
    rw [holo_numbers_code186]
    decide
  · exact row_decode_of_list_query directData 1888 (sortPair 39 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 55) 9 8 3 3 186
      masks039 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[186]!.signs[8]! = (-1)
    rw [holo_signs_code186]
    decide
  · exact Or.inr rfl

theorem holo_rows_code186 :
    ∀ i : Fin ((holoCoordinates directData).gram 186).dimension,
      HoloRowSound directData (186 : Fin 256) i := by
  apply holo_rows_of_natural directData 186 9 holo_dimension_code186
  intro j
  fin_cases j
  · exact holo_row_code186_index000
  · exact holo_row_code186_index001
  · exact holo_row_code186_index002
  · exact holo_row_code186_index003
  · exact holo_row_code186_index004
  · exact holo_row_code186_index005
  · exact holo_row_code186_index006
  · exact holo_row_code186_index007
  · exact holo_row_code186_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code186_index000 :
    MixedNaturalRow directData (186 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 186 0 199 (2,65) 1
  · change directData.mixedMaps[186]!.pairNumbers[0]! = 199
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,65) 8 8 2 3 186
      masks002 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[0]! = 1
    rw [mixed_signs_code186]
    decide
  · exact Or.inl rfl

theorem mixed_row_code186_index001 :
    MixedNaturalRow directData (186 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 186 1 1600 (23,59) 1
  · change directData.mixedMaps[186]!.pairNumbers[1]! = 1600
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,59) 2 2 8 9 186
      masks023 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[1]! = 1
    rw [mixed_signs_code186]
    decide
  · exact Or.inl rfl

theorem mixed_row_code186_index002 :
    MixedNaturalRow directData (186 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 186 2 1732 (25,57) 1
  · change directData.mixedMaps[186]!.pairNumbers[2]! = 1732
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,57) 10 10 0 1 186
      masks025 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[2]! = 1
    rw [mixed_signs_code186]
    decide
  · exact Or.inl rfl

theorem mixed_row_code186_index003 :
    MixedNaturalRow directData (186 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 186 3 1668 (24,60) (-1)
  · change directData.mixedMaps[186]!.pairNumbers[3]! = 1668
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,60) 10 2 0 9 186
      masks024 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[3]! = (-1)
    rw [mixed_signs_code186]
    decide
  · exact Or.inr rfl

theorem mixed_row_code186_index004 :
    MixedNaturalRow directData (186 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 186 4 1800 (26,58) (-1)
  · change directData.mixedMaps[186]!.pairNumbers[4]! = 1800
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,58) 2 10 8 1 186
      masks026 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[4]! = (-1)
    rw [mixed_signs_code186]
    decide
  · exact Or.inr rfl

theorem mixed_row_code186_index005 :
    MixedNaturalRow directData (186 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 186 5 1272 (18,66) (-1)
  · change directData.mixedMaps[186]!.pairNumbers[5]! = 1272
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,66) 10 8 0 3 186
      masks018 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[5]! = (-1)
    rw [mixed_signs_code186]
    decide
  · exact Or.inr rfl

theorem mixed_row_code186_index006 :
    MixedNaturalRow directData (186 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 186 6 2208 (32,64) (-1)
  · change directData.mixedMaps[186]!.pairNumbers[6]! = 2208
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,64) 8 10 2 1 186
      masks032 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[6]! = (-1)
    rw [mixed_signs_code186]
    decide
  · exact Or.inr rfl

theorem mixed_row_code186_index007 :
    MixedNaturalRow directData (186 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 186 7 3844 (57,25) 1
  · change directData.mixedMaps[186]!.pairNumbers[7]! = 3844
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,25) 0 1 10 10 186
      masks057 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[7]! = 1
    rw [mixed_signs_code186]
    decide
  · exact Or.inl rfl

theorem mixed_row_code186_index008 :
    MixedNaturalRow directData (186 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 186 8 3976 (59,23) 1
  · change directData.mixedMaps[186]!.pairNumbers[8]! = 3976
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,23) 8 9 2 2 186
      masks059 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[8]! = 1
    rw [mixed_signs_code186]
    decide
  · exact Or.inl rfl

theorem mixed_row_code186_index009 :
    MixedNaturalRow directData (186 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 186 9 3912 (58,26) (-1)
  · change directData.mixedMaps[186]!.pairNumbers[9]! = 3912
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,26) 8 1 2 10 186
      masks058 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[9]! = (-1)
    rw [mixed_signs_code186]
    decide
  · exact Or.inr rfl

theorem mixed_row_code186_index010 :
    MixedNaturalRow directData (186 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 186 10 4044 (60,24) (-1)
  · change directData.mixedMaps[186]!.pairNumbers[10]! = 4044
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,24) 0 9 10 2 186
      masks060 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[10]! = (-1)
    rw [mixed_signs_code186]
    decide
  · exact Or.inr rfl

theorem mixed_row_code186_index011 :
    MixedNaturalRow directData (186 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 186 11 4357 (65,2) 1
  · change directData.mixedMaps[186]!.pairNumbers[11]! = 4357
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,2) 2 3 8 8 186
      masks065 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[11]! = 1
    rw [mixed_signs_code186]
    decide
  · exact Or.inl rfl

theorem mixed_row_code186_index012 :
    MixedNaturalRow directData (186 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 186 12 4320 (64,32) (-1)
  · change directData.mixedMaps[186]!.pairNumbers[12]! = 4320
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,32) 2 1 8 10 186
      masks064 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[12]! = (-1)
    rw [mixed_signs_code186]
    decide
  · exact Or.inr rfl

theorem mixed_row_code186_index013 :
    MixedNaturalRow directData (186 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 186 13 4440 (66,18) (-1)
  · change directData.mixedMaps[186]!.pairNumbers[13]! = 4440
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,18) 0 3 10 8 186
      masks066 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[13]! = (-1)
    rw [mixed_signs_code186]
    decide
  · exact Or.inr rfl

theorem mixed_row_code186_index014 :
    MixedNaturalRow directData (186 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 186 14 3328 (49,45) (-1)
  · change directData.mixedMaps[186]!.pairNumbers[14]! = 3328
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,45) 9 9 3 2 186
      masks049 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[14]! = (-1)
    rw [mixed_signs_code186]
    decide
  · exact Or.inr rfl

theorem mixed_row_code186_index015 :
    MixedNaturalRow directData (186 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 186 15 3724 (55,39) (-1)
  · change directData.mixedMaps[186]!.pairNumbers[15]! = 3724
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,39) 3 3 9 8 186
      masks055 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[15]! = (-1)
    rw [mixed_signs_code186]
    decide
  · exact Or.inr rfl

theorem mixed_row_code186_index016 :
    MixedNaturalRow directData (186 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 186 16 2668 (39,55) (-1)
  · change directData.mixedMaps[186]!.pairNumbers[16]! = 2668
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,55) 9 8 3 3 186
      masks039 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[16]! = (-1)
    rw [mixed_signs_code186]
    decide
  · exact Or.inr rfl

theorem mixed_row_code186_index017 :
    MixedNaturalRow directData (186 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 186 17 3064 (45,49) (-1)
  · change directData.mixedMaps[186]!.pairNumbers[17]! = 3064
    rw [mixed_numbers_code186]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,49) 3 2 9 9 186
      masks045 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[186]!.signs[17]! = (-1)
    rw [mixed_signs_code186]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code186 :
    ∀ i : Fin ((mixedCoordinates directData).gram 186).dimension,
      MixedRowSound directData (186 : Fin 256) i := by
  apply mixed_rows_of_natural directData 186 18 mixed_dimension_code186
  intro j
  fin_cases j
  · exact mixed_row_code186_index000
  · exact mixed_row_code186_index001
  · exact mixed_row_code186_index002
  · exact mixed_row_code186_index003
  · exact mixed_row_code186_index004
  · exact mixed_row_code186_index005
  · exact mixed_row_code186_index006
  · exact mixed_row_code186_index007
  · exact mixed_row_code186_index008
  · exact mixed_row_code186_index009
  · exact mixed_row_code186_index010
  · exact mixed_row_code186_index011
  · exact mixed_row_code186_index012
  · exact mixed_row_code186_index013
  · exact mixed_row_code186_index014
  · exact mixed_row_code186_index015
  · exact mixed_row_code186_index016
  · exact mixed_row_code186_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
