/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart07.holo_row_code041_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code041_index000 :
    HoloNaturalRow directData (41 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 41 0 112 (sortPair 1 46) 1
  · change directData.holoMaps[41]!.pairNumbers[0]! = 112
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 112 (sortPair 1 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 46) 8 0 1 2 41
      masks001 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[0]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_row_code041_index001 :
    HoloNaturalRow directData (41 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 41 1 1583 (sortPair 30 38) 1
  · change directData.holoMaps[41]!.pairNumbers[1]! = 1583
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 1583 (sortPair 30 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 38) 0 2 9 0 41
      masks030 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[1]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_row_code041_index002 :
    HoloNaturalRow directData (41 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 41 2 1618 (sortPair 31 37) 1
  · change directData.holoMaps[41]!.pairNumbers[2]! = 1618
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 1618 (sortPair 31 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 37) 8 2 1 0 41
      masks031 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[2]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_row_code041_index003 :
    HoloNaturalRow directData (41 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 41 3 1656 (sortPair 32 40) 1
  · change directData.holoMaps[41]!.pairNumbers[3]! = 1656
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 1656 (sortPair 32 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 40) 8 10 1 8 41
      masks032 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[3]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_row_code041_index004 :
    HoloNaturalRow directData (41 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 41 4 1689 (sortPair 33 39) 1
  · change directData.holoMaps[41]!.pairNumbers[4]! = 1689
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 1689 (sortPair 33 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 39) 0 10 9 8 41
      masks033 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[4]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_row_code041_index005 :
    HoloNaturalRow directData (41 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 41 5 1352 (sortPair 24 44) (-1)
  · change directData.holoMaps[41]!.pairNumbers[5]! = 1352
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 1352 (sortPair 24 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 44) 10 2 3 0 41
      masks024 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[5]! = (-1)
    rw [holo_signs_code041]
    decide
  · exact Or.inr rfl

theorem holo_row_code041_index006 :
    HoloNaturalRow directData (41 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 41 6 1031 (sortPair 17 45) (-1)
  · change directData.holoMaps[41]!.pairNumbers[6]! = 1031
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 1031 (sortPair 17 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 45) 10 0 3 2 41
      masks017 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[6]! = (-1)
    rw [holo_signs_code041]
    decide
  · exact Or.inr rfl

theorem holo_row_code041_index007 :
    HoloNaturalRow directData (41 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 41 7 2106 (sortPair 48 66) 1
  · change directData.holoMaps[41]!.pairNumbers[7]! = 2106
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 2106 (sortPair 48 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 66) 9 1 0 3 41
      masks048 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[7]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_row_code041_index008 :
    HoloNaturalRow directData (41 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 41 8 2214 (sortPair 56 58) 1
  · change directData.holoMaps[41]!.pairNumbers[8]! = 2214
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 2214 (sortPair 56 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 58) 1 3 8 1 41
      masks056 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[8]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_rows_code041 :
    ∀ i : Fin ((holoCoordinates directData).gram 41).dimension,
      HoloRowSound directData (41 : Fin 256) i := by
  apply holo_rows_of_natural directData 41 9 holo_dimension_code041
  intro j
  fin_cases j
  · exact holo_row_code041_index000
  · exact holo_row_code041_index001
  · exact holo_row_code041_index002
  · exact holo_row_code041_index003
  · exact holo_row_code041_index004
  · exact holo_row_code041_index005
  · exact holo_row_code041_index006
  · exact holo_row_code041_index007
  · exact holo_row_code041_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code041_index000 :
    MixedNaturalRow directData (41 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 41 0 113 (1,46) 1
  · change directData.mixedMaps[41]!.pairNumbers[0]! = 113
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,46) 8 0 1 2 41
      masks001 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[0]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index001 :
    MixedNaturalRow directData (41 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 41 1 2048 (30,38) 1
  · change directData.mixedMaps[41]!.pairNumbers[1]! = 2048
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,38) 0 2 9 0 41
      masks030 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[1]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index002 :
    MixedNaturalRow directData (41 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 41 2 2114 (31,37) 1
  · change directData.mixedMaps[41]!.pairNumbers[2]! = 2114
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,37) 8 2 1 0 41
      masks031 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[2]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index003 :
    MixedNaturalRow directData (41 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 41 3 2184 (32,40) 1
  · change directData.mixedMaps[41]!.pairNumbers[3]! = 2184
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,40) 8 10 1 8 41
      masks032 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[3]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index004 :
    MixedNaturalRow directData (41 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 41 4 2250 (33,39) 1
  · change directData.mixedMaps[41]!.pairNumbers[4]! = 2250
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,39) 0 10 9 8 41
      masks033 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[4]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index005 :
    MixedNaturalRow directData (41 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 41 5 1652 (24,44) (-1)
  · change directData.mixedMaps[41]!.pairNumbers[5]! = 1652
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,44) 10 2 3 0 41
      masks024 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[5]! = (-1)
    rw [mixed_signs_code041]
    decide
  · exact Or.inr rfl

theorem mixed_row_code041_index006 :
    MixedNaturalRow directData (41 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 41 6 1184 (17,45) (-1)
  · change directData.mixedMaps[41]!.pairNumbers[6]! = 1184
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,45) 10 0 3 2 41
      masks017 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[6]! = (-1)
    rw [mixed_signs_code041]
    decide
  · exact Or.inr rfl

theorem mixed_row_code041_index007 :
    MixedNaturalRow directData (41 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 41 7 2510 (37,31) 1
  · change directData.mixedMaps[41]!.pairNumbers[7]! = 2510
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,31) 1 0 8 2 41
      masks037 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[7]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index008 :
    MixedNaturalRow directData (41 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 41 8 2576 (38,30) 1
  · change directData.mixedMaps[41]!.pairNumbers[8]! = 2576
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,30) 9 0 0 2 41
      masks038 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[8]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index009 :
    MixedNaturalRow directData (41 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 41 9 2646 (39,33) 1
  · change directData.mixedMaps[41]!.pairNumbers[9]! = 2646
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,33) 9 8 0 10 41
      masks039 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[9]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index010 :
    MixedNaturalRow directData (41 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 41 10 2712 (40,32) 1
  · change directData.mixedMaps[41]!.pairNumbers[10]! = 2712
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,32) 1 8 8 10 41
      masks040 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[10]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index011 :
    MixedNaturalRow directData (41 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 41 11 3083 (46,1) 1
  · change directData.mixedMaps[41]!.pairNumbers[11]! = 3083
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,1) 1 2 8 0 41
      masks046 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[11]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index012 :
    MixedNaturalRow directData (41 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 41 12 3032 (45,17) (-1)
  · change directData.mixedMaps[41]!.pairNumbers[12]! = 3032
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,17) 3 2 10 0 41
      masks045 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[12]! = (-1)
    rw [mixed_signs_code041]
    decide
  · exact Or.inr rfl

theorem mixed_row_code041_index013 :
    MixedNaturalRow directData (41 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 41 13 2972 (44,24) (-1)
  · change directData.mixedMaps[41]!.pairNumbers[13]! = 2972
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,24) 3 0 10 2 41
      masks044 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[13]! = (-1)
    rw [mixed_signs_code041]
    decide
  · exact Or.inr rfl

theorem mixed_row_code041_index014 :
    MixedNaturalRow directData (41 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 41 14 3282 (48,66) 1
  · change directData.mixedMaps[41]!.pairNumbers[14]! = 3282
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,66) 9 1 0 3 41
      masks048 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[14]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index015 :
    MixedNaturalRow directData (41 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 41 15 3810 (56,58) 1
  · change directData.mixedMaps[41]!.pairNumbers[15]! = 3810
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,58) 1 3 8 1 41
      masks056 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[15]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index016 :
    MixedNaturalRow directData (41 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 41 16 3942 (58,56) 1
  · change directData.mixedMaps[41]!.pairNumbers[16]! = 3942
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,56) 8 1 1 3 41
      masks058 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[16]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_row_code041_index017 :
    MixedNaturalRow directData (41 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 41 17 4470 (66,48) 1
  · change directData.mixedMaps[41]!.pairNumbers[17]! = 4470
    rw [mixed_numbers_code041]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,48) 0 3 9 1 41
      masks066 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[41]!.signs[17]! = 1
    rw [mixed_signs_code041]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code041 :
    ∀ i : Fin ((mixedCoordinates directData).gram 41).dimension,
      MixedRowSound directData (41 : Fin 256) i := by
  apply mixed_rows_of_natural directData 41 18 mixed_dimension_code041
  intro j
  fin_cases j
  · exact mixed_row_code041_index000
  · exact mixed_row_code041_index001
  · exact mixed_row_code041_index002
  · exact mixed_row_code041_index003
  · exact mixed_row_code041_index004
  · exact mixed_row_code041_index005
  · exact mixed_row_code041_index006
  · exact mixed_row_code041_index007
  · exact mixed_row_code041_index008
  · exact mixed_row_code041_index009
  · exact mixed_row_code041_index010
  · exact mixed_row_code041_index011
  · exact mixed_row_code041_index012
  · exact mixed_row_code041_index013
  · exact mixed_row_code041_index014
  · exact mixed_row_code041_index015
  · exact mixed_row_code041_index016
  · exact mixed_row_code041_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
