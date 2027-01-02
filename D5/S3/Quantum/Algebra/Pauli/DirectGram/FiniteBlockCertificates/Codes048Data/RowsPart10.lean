/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart10
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart10.holo_row_code058_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code058_index000 :
    HoloNaturalRow directData (58 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 58 0 131 (sortPair 1 65) 1
  · change directData.holoMaps[58]!.pairNumbers[0]! = 131
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 131 (sortPair 1 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 65) 8 0 2 3 58
      masks001 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[0]! = 1
    rw [holo_signs_code058]
    decide
  · exact Or.inl rfl

theorem holo_row_code058_index001 :
    HoloNaturalRow directData (58 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 58 1 1323 (sortPair 23 58) 1
  · change directData.holoMaps[58]!.pairNumbers[1]! = 1323
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1323 (sortPair 23 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 58) 2 2 8 1 58
      masks023 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[1]! = 1
    rw [holo_signs_code058]
    decide
  · exact Or.inl rfl

theorem holo_row_code058_index002 :
    HoloNaturalRow directData (58 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 58 2 1365 (sortPair 24 57) 1
  · change directData.holoMaps[58]!.pairNumbers[2]! = 1365
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1365 (sortPair 24 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 57) 10 2 0 1 58
      masks024 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[2]! = 1
    rw [holo_signs_code058]
    decide
  · exact Or.inl rfl

theorem holo_row_code058_index003 :
    HoloNaturalRow directData (58 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 58 3 1410 (sortPair 25 60) 1
  · change directData.holoMaps[58]!.pairNumbers[3]! = 1410
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1410 (sortPair 25 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 60) 10 10 0 9 58
      masks025 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[3]! = 1
    rw [holo_signs_code058]
    decide
  · exact Or.inl rfl

theorem holo_row_code058_index004 :
    HoloNaturalRow directData (58 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 58 4 1450 (sortPair 26 59) 1
  · change directData.holoMaps[58]!.pairNumbers[4]! = 1450
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1450 (sortPair 26 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 59) 2 10 8 9 58
      masks026 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[4]! = 1
    rw [holo_signs_code058]
    decide
  · exact Or.inl rfl

theorem holo_row_code058_index005 :
    HoloNaturalRow directData (58 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 58 5 1052 (sortPair 17 66) (-1)
  · change directData.holoMaps[58]!.pairNumbers[5]! = 1052
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1052 (sortPair 17 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 66) 10 0 0 3 58
      masks017 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[5]! = (-1)
    rw [holo_signs_code058]
    decide
  · exact Or.inr rfl

theorem holo_row_code058_index006 :
    HoloNaturalRow directData (58 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 58 6 1645 (sortPair 31 64) (-1)
  · change directData.holoMaps[58]!.pairNumbers[6]! = 1645
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1645 (sortPair 31 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 64) 8 2 2 1 58
      masks031 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[6]! = (-1)
    rw [holo_signs_code058]
    decide
  · exact Or.inr rfl

theorem holo_row_code058_index007 :
    HoloNaturalRow directData (58 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 58 7 2028 (sortPair 45 48) (-1)
  · change directData.holoMaps[58]!.pairNumbers[7]! = 2028
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 2028 (sortPair 45 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 48) 3 2 9 1 58
      masks045 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[7]! = (-1)
    rw [holo_signs_code058]
    decide
  · exact Or.inr rfl

theorem holo_row_code058_index008 :
    HoloNaturalRow directData (58 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 58 8 1860 (sortPair 38 55) (-1)
  · change directData.holoMaps[58]!.pairNumbers[8]! = 1860
    rw [holo_numbers_code058]
    decide
  · exact row_decode_of_list_query directData 1860 (sortPair 38 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 55) 9 0 3 3 58
      masks038 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[58]!.signs[8]! = (-1)
    rw [holo_signs_code058]
    decide
  · exact Or.inr rfl

theorem holo_rows_code058 :
    ∀ i : Fin ((holoCoordinates directData).gram 58).dimension,
      HoloRowSound directData (58 : Fin 256) i := by
  apply holo_rows_of_natural directData 58 9 holo_dimension_code058
  intro j
  fin_cases j
  · exact holo_row_code058_index000
  · exact holo_row_code058_index001
  · exact holo_row_code058_index002
  · exact holo_row_code058_index003
  · exact holo_row_code058_index004
  · exact holo_row_code058_index005
  · exact holo_row_code058_index006
  · exact holo_row_code058_index007
  · exact holo_row_code058_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code058_index000 :
    MixedNaturalRow directData (58 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 58 0 132 (1,65) 1
  · change directData.mixedMaps[58]!.pairNumbers[0]! = 132
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,65) 8 0 2 3 58
      masks001 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[0]! = 1
    rw [mixed_signs_code058]
    decide
  · exact Or.inl rfl

theorem mixed_row_code058_index001 :
    MixedNaturalRow directData (58 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 58 1 1599 (23,58) 1
  · change directData.mixedMaps[58]!.pairNumbers[1]! = 1599
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,58) 2 2 8 1 58
      masks023 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[1]! = 1
    rw [mixed_signs_code058]
    decide
  · exact Or.inl rfl

theorem mixed_row_code058_index002 :
    MixedNaturalRow directData (58 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 58 2 1665 (24,57) 1
  · change directData.mixedMaps[58]!.pairNumbers[2]! = 1665
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,57) 10 2 0 1 58
      masks024 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[2]! = 1
    rw [mixed_signs_code058]
    decide
  · exact Or.inl rfl

theorem mixed_row_code058_index003 :
    MixedNaturalRow directData (58 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 58 3 1735 (25,60) 1
  · change directData.mixedMaps[58]!.pairNumbers[3]! = 1735
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,60) 10 10 0 9 58
      masks025 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[3]! = 1
    rw [mixed_signs_code058]
    decide
  · exact Or.inl rfl

theorem mixed_row_code058_index004 :
    MixedNaturalRow directData (58 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 58 4 1801 (26,59) 1
  · change directData.mixedMaps[58]!.pairNumbers[4]! = 1801
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,59) 2 10 8 9 58
      masks026 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[4]! = 1
    rw [mixed_signs_code058]
    decide
  · exact Or.inl rfl

theorem mixed_row_code058_index005 :
    MixedNaturalRow directData (58 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 58 5 1205 (17,66) (-1)
  · change directData.mixedMaps[58]!.pairNumbers[5]! = 1205
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,66) 10 0 0 3 58
      masks017 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[5]! = (-1)
    rw [mixed_signs_code058]
    decide
  · exact Or.inr rfl

theorem mixed_row_code058_index006 :
    MixedNaturalRow directData (58 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 58 6 2141 (31,64) (-1)
  · change directData.mixedMaps[58]!.pairNumbers[6]! = 2141
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,64) 8 2 2 1 58
      masks031 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[6]! = (-1)
    rw [mixed_signs_code058]
    decide
  · exact Or.inr rfl

theorem mixed_row_code058_index007 :
    MixedNaturalRow directData (58 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 58 7 3843 (57,24) 1
  · change directData.mixedMaps[58]!.pairNumbers[7]! = 3843
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,24) 0 1 10 2 58
      masks057 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[7]! = 1
    rw [mixed_signs_code058]
    decide
  · exact Or.inl rfl

theorem mixed_row_code058_index008 :
    MixedNaturalRow directData (58 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 58 8 3909 (58,23) 1
  · change directData.mixedMaps[58]!.pairNumbers[8]! = 3909
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,23) 8 1 2 2 58
      masks058 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[8]! = 1
    rw [mixed_signs_code058]
    decide
  · exact Or.inl rfl

theorem mixed_row_code058_index009 :
    MixedNaturalRow directData (58 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 58 9 3979 (59,26) 1
  · change directData.mixedMaps[58]!.pairNumbers[9]! = 3979
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,26) 8 9 2 10 58
      masks059 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[9]! = 1
    rw [mixed_signs_code058]
    decide
  · exact Or.inl rfl

theorem mixed_row_code058_index010 :
    MixedNaturalRow directData (58 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 58 10 4045 (60,25) 1
  · change directData.mixedMaps[58]!.pairNumbers[10]! = 4045
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,25) 0 9 10 10 58
      masks060 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[10]! = 1
    rw [mixed_signs_code058]
    decide
  · exact Or.inl rfl

theorem mixed_row_code058_index011 :
    MixedNaturalRow directData (58 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 58 11 4356 (65,1) 1
  · change directData.mixedMaps[58]!.pairNumbers[11]! = 4356
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,1) 2 3 8 0 58
      masks065 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[11]! = 1
    rw [mixed_signs_code058]
    decide
  · exact Or.inl rfl

theorem mixed_row_code058_index012 :
    MixedNaturalRow directData (58 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 58 12 4319 (64,31) (-1)
  · change directData.mixedMaps[58]!.pairNumbers[12]! = 4319
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,31) 2 1 8 2 58
      masks064 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[12]! = (-1)
    rw [mixed_signs_code058]
    decide
  · exact Or.inr rfl

theorem mixed_row_code058_index013 :
    MixedNaturalRow directData (58 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 58 13 4439 (66,17) (-1)
  · change directData.mixedMaps[58]!.pairNumbers[13]! = 4439
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,17) 0 3 10 0 58
      masks066 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[13]! = (-1)
    rw [mixed_signs_code058]
    decide
  · exact Or.inr rfl

theorem mixed_row_code058_index014 :
    MixedNaturalRow directData (58 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 58 14 3261 (48,45) (-1)
  · change directData.mixedMaps[58]!.pairNumbers[14]! = 3261
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,45) 9 1 3 2 58
      masks048 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[14]! = (-1)
    rw [mixed_signs_code058]
    decide
  · exact Or.inr rfl

theorem mixed_row_code058_index015 :
    MixedNaturalRow directData (58 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 58 15 3723 (55,38) (-1)
  · change directData.mixedMaps[58]!.pairNumbers[15]! = 3723
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,38) 3 3 9 0 58
      masks055 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[15]! = (-1)
    rw [mixed_signs_code058]
    decide
  · exact Or.inr rfl

theorem mixed_row_code058_index016 :
    MixedNaturalRow directData (58 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 58 16 2601 (38,55) (-1)
  · change directData.mixedMaps[58]!.pairNumbers[16]! = 2601
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,55) 9 0 3 3 58
      masks038 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[16]! = (-1)
    rw [mixed_signs_code058]
    decide
  · exact Or.inr rfl

theorem mixed_row_code058_index017 :
    MixedNaturalRow directData (58 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 58 17 3063 (45,48) (-1)
  · change directData.mixedMaps[58]!.pairNumbers[17]! = 3063
    rw [mixed_numbers_code058]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,48) 3 2 9 1 58
      masks045 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[58]!.signs[17]! = (-1)
    rw [mixed_signs_code058]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code058 :
    ∀ i : Fin ((mixedCoordinates directData).gram 58).dimension,
      MixedRowSound directData (58 : Fin 256) i := by
  apply mixed_rows_of_natural directData 58 18 mixed_dimension_code058
  intro j
  fin_cases j
  · exact mixed_row_code058_index000
  · exact mixed_row_code058_index001
  · exact mixed_row_code058_index002
  · exact mixed_row_code058_index003
  · exact mixed_row_code058_index004
  · exact mixed_row_code058_index005
  · exact mixed_row_code058_index006
  · exact mixed_row_code058_index007
  · exact mixed_row_code058_index008
  · exact mixed_row_code058_index009
  · exact mixed_row_code058_index010
  · exact mixed_row_code058_index011
  · exact mixed_row_code058_index012
  · exact mixed_row_code058_index013
  · exact mixed_row_code058_index014
  · exact mixed_row_code058_index015
  · exact mixed_row_code058_index016
  · exact mixed_row_code058_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
