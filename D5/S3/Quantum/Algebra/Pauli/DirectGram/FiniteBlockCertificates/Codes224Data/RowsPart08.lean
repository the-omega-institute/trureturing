/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart08.holo_row_code232_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code232_index000 :
    HoloNaturalRow directData (232 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 232 0 167 (sortPair 2 36) 1
  · change directData.holoMaps[232]!.pairNumbers[0]! = 167
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 167 (sortPair 2 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 36) 8 8 0 6 232
      masks002 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[0]! = 1
    rw [holo_signs_code232]
    decide
  · exact Or.inl rfl

theorem holo_row_code232_index001 :
    HoloNaturalRow directData (232 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 232 1 758 (sortPair 12 32) 1
  · change directData.holoMaps[232]!.pairNumbers[1]! = 758
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 758 (sortPair 12 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 32) 0 4 8 10 232
      masks012 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[1]! = 1
    rw [holo_signs_code232]
    decide
  · exact Or.inl rfl

theorem holo_row_code232_index002 :
    HoloNaturalRow directData (232 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 232 2 863 (sortPair 14 30) 1
  · change directData.holoMaps[232]!.pairNumbers[2]! = 863
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 863 (sortPair 14 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 30) 8 12 0 2 232
      masks014 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[2]! = 1
    rw [holo_signs_code232]
    decide
  · exact Or.inl rfl

theorem holo_row_code232_index003 :
    HoloNaturalRow directData (232 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 232 3 813 (sortPair 13 33) (-1)
  · change directData.holoMaps[232]!.pairNumbers[3]! = 813
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 813 (sortPair 13 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 33) 8 4 0 10 232
      masks013 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[3]! = (-1)
    rw [holo_signs_code232]
    decide
  · exact Or.inr rfl

theorem holo_row_code232_index004 :
    HoloNaturalRow directData (232 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 232 4 916 (sortPair 15 31) (-1)
  · change directData.holoMaps[232]!.pairNumbers[4]! = 916
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 916 (sortPair 15 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 31) 0 12 8 2 232
      masks015 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[4]! = (-1)
    rw [holo_signs_code232]
    decide
  · exact Or.inr rfl

theorem holo_row_code232_index005 :
    HoloNaturalRow directData (232 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 232 5 649 (sortPair 10 34) (-1)
  · change directData.holoMaps[232]!.pairNumbers[5]! = 649
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 649 (sortPair 10 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 34) 12 12 4 2 232
      masks010 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[5]! = (-1)
    rw [holo_signs_code232]
    decide
  · exact Or.inr rfl

theorem holo_row_code232_index006 :
    HoloNaturalRow directData (232 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 232 6 416 (sortPair 6 35) (-1)
  · change directData.holoMaps[232]!.pairNumbers[6]! = 416
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 416 (sortPair 6 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 35) 12 8 4 6 232
      masks006 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[6]! = (-1)
    rw [holo_signs_code232]
    decide
  · exact Or.inr rfl

theorem holo_row_code232_index007 :
    HoloNaturalRow directData (232 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 232 7 1246 (sortPair 22 25) (-1)
  · change directData.holoMaps[232]!.pairNumbers[7]! = 1246
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 1246 (sortPair 22 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 25) 2 4 10 10 232
      masks022 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[7]! = (-1)
    rw [holo_signs_code232]
    decide
  · exact Or.inr rfl

theorem holo_row_code232_index008 :
    HoloNaturalRow directData (232 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 232 8 1064 (sortPair 18 29) (-1)
  · change directData.holoMaps[232]!.pairNumbers[8]! = 1064
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 1064 (sortPair 18 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 29) 10 8 2 6 232
      masks018 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[8]! = (-1)
    rw [holo_signs_code232]
    decide
  · exact Or.inr rfl

theorem holo_rows_code232 :
    ∀ i : Fin ((holoCoordinates directData).gram 232).dimension,
      HoloRowSound directData (232 : Fin 256) i := by
  apply holo_rows_of_natural directData 232 9 holo_dimension_code232
  intro j
  fin_cases j
  · exact holo_row_code232_index000
  · exact holo_row_code232_index001
  · exact holo_row_code232_index002
  · exact holo_row_code232_index003
  · exact holo_row_code232_index004
  · exact holo_row_code232_index005
  · exact holo_row_code232_index006
  · exact holo_row_code232_index007
  · exact holo_row_code232_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code232_index000 :
    MixedNaturalRow directData (232 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 232 0 170 (2,36) 1
  · change directData.mixedMaps[232]!.pairNumbers[0]! = 170
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,36) 8 8 0 6 232
      masks002 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[0]! = 1
    rw [mixed_signs_code232]
    decide
  · exact Or.inl rfl

theorem mixed_row_code232_index001 :
    MixedNaturalRow directData (232 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 232 1 836 (12,32) 1
  · change directData.mixedMaps[232]!.pairNumbers[1]! = 836
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,32) 0 4 8 10 232
      masks012 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[1]! = 1
    rw [mixed_signs_code232]
    decide
  · exact Or.inl rfl

theorem mixed_row_code232_index002 :
    MixedNaturalRow directData (232 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 232 2 968 (14,30) 1
  · change directData.mixedMaps[232]!.pairNumbers[2]! = 968
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,30) 8 12 0 2 232
      masks014 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[2]! = 1
    rw [mixed_signs_code232]
    decide
  · exact Or.inl rfl

theorem mixed_row_code232_index003 :
    MixedNaturalRow directData (232 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 232 3 904 (13,33) (-1)
  · change directData.mixedMaps[232]!.pairNumbers[3]! = 904
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,33) 8 4 0 10 232
      masks013 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[3]! = (-1)
    rw [mixed_signs_code232]
    decide
  · exact Or.inr rfl

theorem mixed_row_code232_index004 :
    MixedNaturalRow directData (232 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 232 4 1036 (15,31) (-1)
  · change directData.mixedMaps[232]!.pairNumbers[4]! = 1036
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,31) 0 12 8 2 232
      masks015 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[4]! = (-1)
    rw [mixed_signs_code232]
    decide
  · exact Or.inr rfl

theorem mixed_row_code232_index005 :
    MixedNaturalRow directData (232 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 232 5 704 (10,34) (-1)
  · change directData.mixedMaps[232]!.pairNumbers[5]! = 704
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,34) 12 12 4 2 232
      masks010 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[5]! = (-1)
    rw [mixed_signs_code232]
    decide
  · exact Or.inr rfl

theorem mixed_row_code232_index006 :
    MixedNaturalRow directData (232 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 232 6 437 (6,35) (-1)
  · change directData.mixedMaps[232]!.pairNumbers[6]! = 437
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,35) 12 8 4 6 232
      masks006 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[6]! = (-1)
    rw [mixed_signs_code232]
    decide
  · exact Or.inr rfl

theorem mixed_row_code232_index007 :
    MixedNaturalRow directData (232 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 232 7 2024 (30,14) 1
  · change directData.mixedMaps[232]!.pairNumbers[7]! = 2024
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,14) 0 2 8 12 232
      masks030 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[7]! = 1
    rw [mixed_signs_code232]
    decide
  · exact Or.inl rfl

theorem mixed_row_code232_index008 :
    MixedNaturalRow directData (232 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 232 8 2156 (32,12) 1
  · change directData.mixedMaps[232]!.pairNumbers[8]! = 2156
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,12) 8 10 0 4 232
      masks032 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[8]! = 1
    rw [mixed_signs_code232]
    decide
  · exact Or.inl rfl

theorem mixed_row_code232_index009 :
    MixedNaturalRow directData (232 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 232 9 2092 (31,15) (-1)
  · change directData.mixedMaps[232]!.pairNumbers[9]! = 2092
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,15) 8 2 0 12 232
      masks031 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[9]! = (-1)
    rw [mixed_signs_code232]
    decide
  · exact Or.inr rfl

theorem mixed_row_code232_index010 :
    MixedNaturalRow directData (232 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 232 10 2224 (33,13) (-1)
  · change directData.mixedMaps[232]!.pairNumbers[10]! = 2224
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,13) 0 10 8 4 232
      masks033 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[10]! = (-1)
    rw [mixed_signs_code232]
    decide
  · exact Or.inr rfl

theorem mixed_row_code232_index011 :
    MixedNaturalRow directData (232 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 232 11 2414 (36,2) 1
  · change directData.mixedMaps[232]!.pairNumbers[11]! = 2414
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,2) 0 6 8 8 232
      masks036 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[11]! = 1
    rw [mixed_signs_code232]
    decide
  · exact Or.inl rfl

theorem mixed_row_code232_index012 :
    MixedNaturalRow directData (232 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 232 12 2351 (35,6) (-1)
  · change directData.mixedMaps[232]!.pairNumbers[12]! = 2351
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,6) 4 6 12 8 232
      masks035 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[12]! = (-1)
    rw [mixed_signs_code232]
    decide
  · exact Or.inr rfl

theorem mixed_row_code232_index013 :
    MixedNaturalRow directData (232 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 232 13 2288 (34,10) (-1)
  · change directData.mixedMaps[232]!.pairNumbers[13]! = 2288
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,10) 4 2 12 12 232
      masks034 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[13]! = (-1)
    rw [mixed_signs_code232]
    decide
  · exact Or.inr rfl

theorem mixed_row_code232_index014 :
    MixedNaturalRow directData (232 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 232 14 1697 (25,22) (-1)
  · change directData.mixedMaps[232]!.pairNumbers[14]! = 1697
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,22) 10 10 2 4 232
      masks025 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[14]! = (-1)
    rw [mixed_signs_code232]
    decide
  · exact Or.inr rfl

theorem mixed_row_code232_index015 :
    MixedNaturalRow directData (232 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 232 15 1961 (29,18) (-1)
  · change directData.mixedMaps[232]!.pairNumbers[15]! = 1961
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,18) 2 6 10 8 232
      masks029 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[15]! = (-1)
    rw [mixed_signs_code232]
    decide
  · exact Or.inr rfl

theorem mixed_row_code232_index016 :
    MixedNaturalRow directData (232 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 232 16 1235 (18,29) (-1)
  · change directData.mixedMaps[232]!.pairNumbers[16]! = 1235
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,29) 10 8 2 6 232
      masks018 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[16]! = (-1)
    rw [mixed_signs_code232]
    decide
  · exact Or.inr rfl

theorem mixed_row_code232_index017 :
    MixedNaturalRow directData (232 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 232 17 1499 (22,25) (-1)
  · change directData.mixedMaps[232]!.pairNumbers[17]! = 1499
    rw [mixed_numbers_code232]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,25) 2 4 10 10 232
      masks022 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[232]!.signs[17]! = (-1)
    rw [mixed_signs_code232]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code232 :
    ∀ i : Fin ((mixedCoordinates directData).gram 232).dimension,
      MixedRowSound directData (232 : Fin 256) i := by
  apply mixed_rows_of_natural directData 232 18 mixed_dimension_code232
  intro j
  fin_cases j
  · exact mixed_row_code232_index000
  · exact mixed_row_code232_index001
  · exact mixed_row_code232_index002
  · exact mixed_row_code232_index003
  · exact mixed_row_code232_index004
  · exact mixed_row_code232_index005
  · exact mixed_row_code232_index006
  · exact mixed_row_code232_index007
  · exact mixed_row_code232_index008
  · exact mixed_row_code232_index009
  · exact mixed_row_code232_index010
  · exact mixed_row_code232_index011
  · exact mixed_row_code232_index012
  · exact mixed_row_code232_index013
  · exact mixed_row_code232_index014
  · exact mixed_row_code232_index015
  · exact mixed_row_code232_index016
  · exact mixed_row_code232_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
