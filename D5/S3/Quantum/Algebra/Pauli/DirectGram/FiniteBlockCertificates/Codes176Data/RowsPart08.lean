/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart08.holo_row_code184_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code184_index000 :
    HoloNaturalRow directData (184 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 184 0 197 (sortPair 2 66) 1
  · change directData.holoMaps[184]!.pairNumbers[0]! = 197
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 197 (sortPair 2 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 66) 8 8 0 3 184
      masks002 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[0]! = 1
    rw [holo_signs_code184]
    decide
  · exact Or.inl rfl

theorem holo_row_code184_index001 :
    HoloNaturalRow directData (184 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 184 1 1604 (sortPair 30 59) 1
  · change directData.holoMaps[184]!.pairNumbers[1]! = 1604
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1604 (sortPair 30 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 59) 0 2 8 9 184
      masks030 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[1]! = 1
    rw [holo_signs_code184]
    decide
  · exact Or.inl rfl

theorem holo_row_code184_index002 :
    HoloNaturalRow directData (184 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 184 2 1673 (sortPair 32 57) 1
  · change directData.holoMaps[184]!.pairNumbers[2]! = 1673
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1673 (sortPair 32 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 57) 8 10 0 1 184
      masks032 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[2]! = 1
    rw [holo_signs_code184]
    decide
  · exact Or.inl rfl

theorem holo_row_code184_index003 :
    HoloNaturalRow directData (184 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 184 3 1641 (sortPair 31 60) (-1)
  · change directData.holoMaps[184]!.pairNumbers[3]! = 1641
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1641 (sortPair 31 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 60) 8 2 0 9 184
      masks031 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[3]! = (-1)
    rw [holo_signs_code184]
    decide
  · exact Or.inr rfl

theorem holo_row_code184_index004 :
    HoloNaturalRow directData (184 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 184 4 1708 (sortPair 33 58) (-1)
  · change directData.holoMaps[184]!.pairNumbers[4]! = 1708
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1708 (sortPair 33 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 58) 0 10 8 1 184
      masks033 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[4]! = (-1)
    rw [holo_signs_code184]
    decide
  · exact Or.inr rfl

theorem holo_row_code184_index005 :
    HoloNaturalRow directData (184 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 184 5 1414 (sortPair 25 64) (-1)
  · change directData.holoMaps[184]!.pairNumbers[5]! = 1414
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1414 (sortPair 25 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 64) 10 10 2 1 184
      masks025 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[5]! = (-1)
    rw [holo_signs_code184]
    decide
  · exact Or.inr rfl

theorem holo_row_code184_index006 :
    HoloNaturalRow directData (184 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 184 6 1100 (sortPair 18 65) (-1)
  · change directData.holoMaps[184]!.pairNumbers[6]! = 1100
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1100 (sortPair 18 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 65) 10 8 2 3 184
      masks018 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[6]! = (-1)
    rw [holo_signs_code184]
    decide
  · exact Or.inr rfl

theorem holo_row_code184_index007 :
    HoloNaturalRow directData (184 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 184 7 2050 (sortPair 46 49) (-1)
  · change directData.holoMaps[184]!.pairNumbers[7]! = 2050
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 2050 (sortPair 46 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 49) 1 2 9 9 184
      masks046 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[7]! = (-1)
    rw [holo_signs_code184]
    decide
  · exact Or.inr rfl

theorem holo_row_code184_index008 :
    HoloNaturalRow directData (184 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 184 8 1889 (sortPair 39 56) (-1)
  · change directData.holoMaps[184]!.pairNumbers[8]! = 1889
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1889 (sortPair 39 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 56) 9 8 1 3 184
      masks039 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[8]! = (-1)
    rw [holo_signs_code184]
    decide
  · exact Or.inr rfl

theorem holo_rows_code184 :
    ∀ i : Fin ((holoCoordinates directData).gram 184).dimension,
      HoloRowSound directData (184 : Fin 256) i := by
  apply holo_rows_of_natural directData 184 9 holo_dimension_code184
  intro j
  fin_cases j
  · exact holo_row_code184_index000
  · exact holo_row_code184_index001
  · exact holo_row_code184_index002
  · exact holo_row_code184_index003
  · exact holo_row_code184_index004
  · exact holo_row_code184_index005
  · exact holo_row_code184_index006
  · exact holo_row_code184_index007
  · exact holo_row_code184_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code184_index000 :
    MixedNaturalRow directData (184 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 184 0 200 (2,66) 1
  · change directData.mixedMaps[184]!.pairNumbers[0]! = 200
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,66) 8 8 0 3 184
      masks002 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[0]! = 1
    rw [mixed_signs_code184]
    decide
  · exact Or.inl rfl

theorem mixed_row_code184_index001 :
    MixedNaturalRow directData (184 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 184 1 2069 (30,59) 1
  · change directData.mixedMaps[184]!.pairNumbers[1]! = 2069
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,59) 0 2 8 9 184
      masks030 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[1]! = 1
    rw [mixed_signs_code184]
    decide
  · exact Or.inl rfl

theorem mixed_row_code184_index002 :
    MixedNaturalRow directData (184 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 184 2 2201 (32,57) 1
  · change directData.mixedMaps[184]!.pairNumbers[2]! = 2201
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,57) 8 10 0 1 184
      masks032 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[2]! = 1
    rw [mixed_signs_code184]
    decide
  · exact Or.inl rfl

theorem mixed_row_code184_index003 :
    MixedNaturalRow directData (184 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 184 3 2137 (31,60) (-1)
  · change directData.mixedMaps[184]!.pairNumbers[3]! = 2137
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,60) 8 2 0 9 184
      masks031 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[3]! = (-1)
    rw [mixed_signs_code184]
    decide
  · exact Or.inr rfl

theorem mixed_row_code184_index004 :
    MixedNaturalRow directData (184 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 184 4 2269 (33,58) (-1)
  · change directData.mixedMaps[184]!.pairNumbers[4]! = 2269
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,58) 0 10 8 1 184
      masks033 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[4]! = (-1)
    rw [mixed_signs_code184]
    decide
  · exact Or.inr rfl

theorem mixed_row_code184_index005 :
    MixedNaturalRow directData (184 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 184 5 1739 (25,64) (-1)
  · change directData.mixedMaps[184]!.pairNumbers[5]! = 1739
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,64) 10 10 2 1 184
      masks025 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[5]! = (-1)
    rw [mixed_signs_code184]
    decide
  · exact Or.inr rfl

theorem mixed_row_code184_index006 :
    MixedNaturalRow directData (184 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 184 6 1271 (18,65) (-1)
  · change directData.mixedMaps[184]!.pairNumbers[6]! = 1271
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,65) 10 8 2 3 184
      masks018 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[6]! = (-1)
    rw [mixed_signs_code184]
    decide
  · exact Or.inr rfl

theorem mixed_row_code184_index007 :
    MixedNaturalRow directData (184 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 184 7 3851 (57,32) 1
  · change directData.mixedMaps[184]!.pairNumbers[7]! = 3851
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,32) 0 1 8 10 184
      masks057 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[7]! = 1
    rw [mixed_signs_code184]
    decide
  · exact Or.inl rfl

theorem mixed_row_code184_index008 :
    MixedNaturalRow directData (184 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 184 8 3983 (59,30) 1
  · change directData.mixedMaps[184]!.pairNumbers[8]! = 3983
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,30) 8 9 0 2 184
      masks059 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[8]! = 1
    rw [mixed_signs_code184]
    decide
  · exact Or.inl rfl

theorem mixed_row_code184_index009 :
    MixedNaturalRow directData (184 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 184 9 3919 (58,33) (-1)
  · change directData.mixedMaps[184]!.pairNumbers[9]! = 3919
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,33) 8 1 0 10 184
      masks058 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[9]! = (-1)
    rw [mixed_signs_code184]
    decide
  · exact Or.inr rfl

theorem mixed_row_code184_index010 :
    MixedNaturalRow directData (184 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 184 10 4051 (60,31) (-1)
  · change directData.mixedMaps[184]!.pairNumbers[10]! = 4051
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,31) 0 9 8 2 184
      masks060 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[10]! = (-1)
    rw [mixed_signs_code184]
    decide
  · exact Or.inr rfl

theorem mixed_row_code184_index011 :
    MixedNaturalRow directData (184 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 184 11 4424 (66,2) 1
  · change directData.mixedMaps[184]!.pairNumbers[11]! = 4424
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,2) 0 3 8 8 184
      masks066 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[11]! = 1
    rw [mixed_signs_code184]
    decide
  · exact Or.inl rfl

theorem mixed_row_code184_index012 :
    MixedNaturalRow directData (184 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 184 12 4373 (65,18) (-1)
  · change directData.mixedMaps[184]!.pairNumbers[12]! = 4373
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,18) 2 3 10 8 184
      masks065 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[12]! = (-1)
    rw [mixed_signs_code184]
    decide
  · exact Or.inr rfl

theorem mixed_row_code184_index013 :
    MixedNaturalRow directData (184 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 184 13 4313 (64,25) (-1)
  · change directData.mixedMaps[184]!.pairNumbers[13]! = 4313
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,25) 2 1 10 10 184
      masks064 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[13]! = (-1)
    rw [mixed_signs_code184]
    decide
  · exact Or.inr rfl

theorem mixed_row_code184_index014 :
    MixedNaturalRow directData (184 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 184 14 3329 (49,46) (-1)
  · change directData.mixedMaps[184]!.pairNumbers[14]! = 3329
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,46) 9 9 1 2 184
      masks049 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[14]! = (-1)
    rw [mixed_signs_code184]
    decide
  · exact Or.inr rfl

theorem mixed_row_code184_index015 :
    MixedNaturalRow directData (184 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 184 15 3791 (56,39) (-1)
  · change directData.mixedMaps[184]!.pairNumbers[15]! = 3791
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,39) 1 3 9 8 184
      masks056 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[15]! = (-1)
    rw [mixed_signs_code184]
    decide
  · exact Or.inr rfl

theorem mixed_row_code184_index016 :
    MixedNaturalRow directData (184 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 184 16 2669 (39,56) (-1)
  · change directData.mixedMaps[184]!.pairNumbers[16]! = 2669
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,56) 9 8 1 3 184
      masks039 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[16]! = (-1)
    rw [mixed_signs_code184]
    decide
  · exact Or.inr rfl

theorem mixed_row_code184_index017 :
    MixedNaturalRow directData (184 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 184 17 3131 (46,49) (-1)
  · change directData.mixedMaps[184]!.pairNumbers[17]! = 3131
    rw [mixed_numbers_code184]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,49) 1 2 9 9 184
      masks046 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[184]!.signs[17]! = (-1)
    rw [mixed_signs_code184]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code184 :
    ∀ i : Fin ((mixedCoordinates directData).gram 184).dimension,
      MixedRowSound directData (184 : Fin 256) i := by
  apply mixed_rows_of_natural directData 184 18 mixed_dimension_code184
  intro j
  fin_cases j
  · exact mixed_row_code184_index000
  · exact mixed_row_code184_index001
  · exact mixed_row_code184_index002
  · exact mixed_row_code184_index003
  · exact mixed_row_code184_index004
  · exact mixed_row_code184_index005
  · exact mixed_row_code184_index006
  · exact mixed_row_code184_index007
  · exact mixed_row_code184_index008
  · exact mixed_row_code184_index009
  · exact mixed_row_code184_index010
  · exact mixed_row_code184_index011
  · exact mixed_row_code184_index012
  · exact mixed_row_code184_index013
  · exact mixed_row_code184_index014
  · exact mixed_row_code184_index015
  · exact mixed_row_code184_index016
  · exact mixed_row_code184_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
