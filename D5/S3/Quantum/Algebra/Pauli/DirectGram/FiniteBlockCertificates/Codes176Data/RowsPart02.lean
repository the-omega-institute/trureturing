/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart02.holo_row_code178_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code178_index000 :
    HoloNaturalRow directData (178 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 178 0 260 (sortPair 3 65) 1
  · change directData.holoMaps[178]!.pairNumbers[0]! = 260
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 260 (sortPair 3 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 65) 0 8 2 3 178
      masks003 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[0]! = 1
    rw [holo_signs_code178]
    decide
  · exact Or.inl rfl

theorem holo_row_code178_index001 :
    HoloNaturalRow directData (178 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 178 1 1325 (sortPair 23 60) 1
  · change directData.holoMaps[178]!.pairNumbers[1]! = 1325
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1325 (sortPair 23 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 60) 2 2 0 9 178
      masks023 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[1]! = 1
    rw [holo_signs_code178]
    decide
  · exact Or.inl rfl

theorem holo_row_code178_index002 :
    HoloNaturalRow directData (178 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 178 2 1448 (sortPair 26 57) 1
  · change directData.holoMaps[178]!.pairNumbers[2]! = 1448
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1448 (sortPair 26 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 57) 2 10 0 1 178
      masks026 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[2]! = 1
    rw [holo_signs_code178]
    decide
  · exact Or.inl rfl

theorem holo_row_code178_index003 :
    HoloNaturalRow directData (178 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 178 3 1408 (sortPair 25 58) (-1)
  · change directData.holoMaps[178]!.pairNumbers[3]! = 1408
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1408 (sortPair 25 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 58) 10 10 8 1 178
      masks025 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[3]! = (-1)
    rw [holo_signs_code178]
    decide
  · exact Or.inr rfl

theorem holo_row_code178_index004 :
    HoloNaturalRow directData (178 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 178 4 1367 (sortPair 24 59) (-1)
  · change directData.holoMaps[178]!.pairNumbers[4]! = 1367
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1367 (sortPair 24 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 59) 10 2 8 9 178
      masks024 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[4]! = (-1)
    rw [holo_signs_code178]
    decide
  · exact Or.inr rfl

theorem holo_row_code178_index005 :
    HoloNaturalRow directData (178 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 178 5 1149 (sortPair 19 66) (-1)
  · change directData.holoMaps[178]!.pairNumbers[5]! = 1149
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1149 (sortPair 19 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 66) 2 8 0 3 178
      masks019 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[5]! = (-1)
    rw [holo_signs_code178]
    decide
  · exact Or.inr rfl

theorem holo_row_code178_index006 :
    HoloNaturalRow directData (178 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 178 6 1714 (sortPair 33 64) (-1)
  · change directData.holoMaps[178]!.pairNumbers[6]! = 1714
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1714 (sortPair 33 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 64) 0 10 2 1 178
      masks033 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[6]! = (-1)
    rw [holo_signs_code178]
    decide
  · exact Or.inr rfl

theorem holo_row_code178_index007 :
    HoloNaturalRow directData (178 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 178 7 2030 (sortPair 45 50) (-1)
  · change directData.holoMaps[178]!.pairNumbers[7]! = 2030
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 2030 (sortPair 45 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 50) 3 2 1 9 178
      masks045 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[7]! = (-1)
    rw [holo_signs_code178]
    decide
  · exact Or.inr rfl

theorem holo_row_code178_index008 :
    HoloNaturalRow directData (178 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 178 8 1915 (sortPair 40 55) (-1)
  · change directData.holoMaps[178]!.pairNumbers[8]! = 1915
    rw [holo_numbers_code178]
    decide
  · exact row_decode_of_list_query directData 1915 (sortPair 40 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 55) 1 8 3 3 178
      masks040 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[178]!.signs[8]! = (-1)
    rw [holo_signs_code178]
    decide
  · exact Or.inr rfl

theorem holo_rows_code178 :
    ∀ i : Fin ((holoCoordinates directData).gram 178).dimension,
      HoloRowSound directData (178 : Fin 256) i := by
  apply holo_rows_of_natural directData 178 9 holo_dimension_code178
  intro j
  fin_cases j
  · exact holo_row_code178_index000
  · exact holo_row_code178_index001
  · exact holo_row_code178_index002
  · exact holo_row_code178_index003
  · exact holo_row_code178_index004
  · exact holo_row_code178_index005
  · exact holo_row_code178_index006
  · exact holo_row_code178_index007
  · exact holo_row_code178_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code178_index000 :
    MixedNaturalRow directData (178 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 178 0 266 (3,65) 1
  · change directData.mixedMaps[178]!.pairNumbers[0]! = 266
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,65) 0 8 2 3 178
      masks003 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[0]! = 1
    rw [mixed_signs_code178]
    decide
  · exact Or.inl rfl

theorem mixed_row_code178_index001 :
    MixedNaturalRow directData (178 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 178 1 1601 (23,60) 1
  · change directData.mixedMaps[178]!.pairNumbers[1]! = 1601
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,60) 2 2 0 9 178
      masks023 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[1]! = 1
    rw [mixed_signs_code178]
    decide
  · exact Or.inl rfl

theorem mixed_row_code178_index002 :
    MixedNaturalRow directData (178 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 178 2 1799 (26,57) 1
  · change directData.mixedMaps[178]!.pairNumbers[2]! = 1799
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,57) 2 10 0 1 178
      masks026 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[2]! = 1
    rw [mixed_signs_code178]
    decide
  · exact Or.inl rfl

theorem mixed_row_code178_index003 :
    MixedNaturalRow directData (178 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 178 3 1733 (25,58) (-1)
  · change directData.mixedMaps[178]!.pairNumbers[3]! = 1733
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,58) 10 10 8 1 178
      masks025 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[3]! = (-1)
    rw [mixed_signs_code178]
    decide
  · exact Or.inr rfl

theorem mixed_row_code178_index004 :
    MixedNaturalRow directData (178 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 178 4 1667 (24,59) (-1)
  · change directData.mixedMaps[178]!.pairNumbers[4]! = 1667
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,59) 10 2 8 9 178
      masks024 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[4]! = (-1)
    rw [mixed_signs_code178]
    decide
  · exact Or.inr rfl

theorem mixed_row_code178_index005 :
    MixedNaturalRow directData (178 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 178 5 1339 (19,66) (-1)
  · change directData.mixedMaps[178]!.pairNumbers[5]! = 1339
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,66) 2 8 0 3 178
      masks019 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[5]! = (-1)
    rw [mixed_signs_code178]
    decide
  · exact Or.inr rfl

theorem mixed_row_code178_index006 :
    MixedNaturalRow directData (178 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 178 6 2275 (33,64) (-1)
  · change directData.mixedMaps[178]!.pairNumbers[6]! = 2275
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,64) 0 10 2 1 178
      masks033 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[6]! = (-1)
    rw [mixed_signs_code178]
    decide
  · exact Or.inr rfl

theorem mixed_row_code178_index007 :
    MixedNaturalRow directData (178 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 178 7 3845 (57,26) 1
  · change directData.mixedMaps[178]!.pairNumbers[7]! = 3845
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,26) 0 1 2 10 178
      masks057 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[7]! = 1
    rw [mixed_signs_code178]
    decide
  · exact Or.inl rfl

theorem mixed_row_code178_index008 :
    MixedNaturalRow directData (178 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 178 8 4043 (60,23) 1
  · change directData.mixedMaps[178]!.pairNumbers[8]! = 4043
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,23) 0 9 2 2 178
      masks060 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[8]! = 1
    rw [mixed_signs_code178]
    decide
  · exact Or.inl rfl

theorem mixed_row_code178_index009 :
    MixedNaturalRow directData (178 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 178 9 3977 (59,24) (-1)
  · change directData.mixedMaps[178]!.pairNumbers[9]! = 3977
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,24) 8 9 10 2 178
      masks059 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[9]! = (-1)
    rw [mixed_signs_code178]
    decide
  · exact Or.inr rfl

theorem mixed_row_code178_index010 :
    MixedNaturalRow directData (178 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 178 10 3911 (58,25) (-1)
  · change directData.mixedMaps[178]!.pairNumbers[10]! = 3911
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,25) 8 1 10 10 178
      masks058 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[10]! = (-1)
    rw [mixed_signs_code178]
    decide
  · exact Or.inr rfl

theorem mixed_row_code178_index011 :
    MixedNaturalRow directData (178 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 178 11 4358 (65,3) 1
  · change directData.mixedMaps[178]!.pairNumbers[11]! = 4358
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,3) 2 3 0 8 178
      masks065 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[11]! = 1
    rw [mixed_signs_code178]
    decide
  · exact Or.inl rfl

theorem mixed_row_code178_index012 :
    MixedNaturalRow directData (178 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 178 12 4321 (64,33) (-1)
  · change directData.mixedMaps[178]!.pairNumbers[12]! = 4321
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,33) 2 1 0 10 178
      masks064 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[12]! = (-1)
    rw [mixed_signs_code178]
    decide
  · exact Or.inr rfl

theorem mixed_row_code178_index013 :
    MixedNaturalRow directData (178 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 178 13 4441 (66,19) (-1)
  · change directData.mixedMaps[178]!.pairNumbers[13]! = 4441
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,19) 0 3 2 8 178
      masks066 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[13]! = (-1)
    rw [mixed_signs_code178]
    decide
  · exact Or.inr rfl

theorem mixed_row_code178_index014 :
    MixedNaturalRow directData (178 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 178 14 3395 (50,45) (-1)
  · change directData.mixedMaps[178]!.pairNumbers[14]! = 3395
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,45) 1 9 3 2 178
      masks050 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[14]! = (-1)
    rw [mixed_signs_code178]
    decide
  · exact Or.inr rfl

theorem mixed_row_code178_index015 :
    MixedNaturalRow directData (178 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 178 15 3725 (55,40) (-1)
  · change directData.mixedMaps[178]!.pairNumbers[15]! = 3725
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,40) 3 3 1 8 178
      masks055 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[15]! = (-1)
    rw [mixed_signs_code178]
    decide
  · exact Or.inr rfl

theorem mixed_row_code178_index016 :
    MixedNaturalRow directData (178 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 178 16 2735 (40,55) (-1)
  · change directData.mixedMaps[178]!.pairNumbers[16]! = 2735
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,55) 1 8 3 3 178
      masks040 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[16]! = (-1)
    rw [mixed_signs_code178]
    decide
  · exact Or.inr rfl

theorem mixed_row_code178_index017 :
    MixedNaturalRow directData (178 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 178 17 3065 (45,50) (-1)
  · change directData.mixedMaps[178]!.pairNumbers[17]! = 3065
    rw [mixed_numbers_code178]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,50) 3 2 1 9 178
      masks045 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[178]!.signs[17]! = (-1)
    rw [mixed_signs_code178]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code178 :
    ∀ i : Fin ((mixedCoordinates directData).gram 178).dimension,
      MixedRowSound directData (178 : Fin 256) i := by
  apply mixed_rows_of_natural directData 178 18 mixed_dimension_code178
  intro j
  fin_cases j
  · exact mixed_row_code178_index000
  · exact mixed_row_code178_index001
  · exact mixed_row_code178_index002
  · exact mixed_row_code178_index003
  · exact mixed_row_code178_index004
  · exact mixed_row_code178_index005
  · exact mixed_row_code178_index006
  · exact mixed_row_code178_index007
  · exact mixed_row_code178_index008
  · exact mixed_row_code178_index009
  · exact mixed_row_code178_index010
  · exact mixed_row_code178_index011
  · exact mixed_row_code178_index012
  · exact mixed_row_code178_index013
  · exact mixed_row_code178_index014
  · exact mixed_row_code178_index015
  · exact mixed_row_code178_index016
  · exact mixed_row_code178_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
