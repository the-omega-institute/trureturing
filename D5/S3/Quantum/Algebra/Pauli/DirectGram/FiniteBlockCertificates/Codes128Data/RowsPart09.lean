/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart09
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart09.holo_row_code139_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code139_index000 :
    HoloNaturalRow directData (139 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 139 0 175 (sortPair 2 44) 1
  · change directData.holoMaps[139]!.pairNumbers[0]! = 175
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 175 (sortPair 2 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 44) 8 8 3 0 139
      masks002 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[0]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_row_code139_index001 :
    HoloNaturalRow directData (139 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 139 1 975 (sortPair 16 39) 1
  · change directData.holoMaps[139]!.pairNumbers[1]! = 975
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 975 (sortPair 16 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 39) 2 0 9 8 139
      masks016 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[1]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_row_code139_index002 :
    HoloNaturalRow directData (139 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 139 2 1072 (sortPair 18 37) 1
  · change directData.holoMaps[139]!.pairNumbers[2]! = 1072
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 1072 (sortPair 18 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 37) 10 8 1 0 139
      masks018 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[2]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_row_code139_index003 :
    HoloNaturalRow directData (139 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 139 3 1026 (sortPair 17 40) (-1)
  · change directData.holoMaps[139]!.pairNumbers[3]! = 1026
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 1026 (sortPair 17 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 40) 10 0 1 8 139
      masks017 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[3]! = (-1)
    rw [holo_signs_code139]
    decide
  · exact Or.inr rfl

theorem holo_row_code139_index004 :
    HoloNaturalRow directData (139 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 139 4 1121 (sortPair 19 38) (-1)
  · change directData.holoMaps[139]!.pairNumbers[4]! = 1121
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 1121 (sortPair 19 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 38) 2 8 9 0 139
      masks019 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[4]! = (-1)
    rw [holo_signs_code139]
    decide
  · exact Or.inr rfl

theorem holo_row_code139_index005 :
    HoloNaturalRow directData (139 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 139 5 1396 (sortPair 25 46) 1
  · change directData.holoMaps[139]!.pairNumbers[5]! = 1396
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 1396 (sortPair 25 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 46) 10 10 1 2 139
      masks025 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[5]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_row_code139_index006 :
    HoloNaturalRow directData (139 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 139 6 1661 (sortPair 32 45) 1
  · change directData.holoMaps[139]!.pairNumbers[6]! = 1661
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 1661 (sortPair 32 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 45) 8 10 3 2 139
      masks032 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[6]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_row_code139_index007 :
    HoloNaturalRow directData (139 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 139 7 2122 (sortPair 49 64) 1
  · change directData.holoMaps[139]!.pairNumbers[7]! = 2122
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 2122 (sortPair 49 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 64) 9 9 2 1 139
      masks049 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[7]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_row_code139_index008 :
    HoloNaturalRow directData (139 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 139 8 2192 (sortPair 54 59) 1
  · change directData.holoMaps[139]!.pairNumbers[8]! = 2192
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 2192 (sortPair 54 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 59) 3 1 8 9 139
      masks054 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[8]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_rows_code139 :
    ∀ i : Fin ((holoCoordinates directData).gram 139).dimension,
      HoloRowSound directData (139 : Fin 256) i := by
  apply holo_rows_of_natural directData 139 9 holo_dimension_code139
  intro j
  fin_cases j
  · exact holo_row_code139_index000
  · exact holo_row_code139_index001
  · exact holo_row_code139_index002
  · exact holo_row_code139_index003
  · exact holo_row_code139_index004
  · exact holo_row_code139_index005
  · exact holo_row_code139_index006
  · exact holo_row_code139_index007
  · exact holo_row_code139_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code139_index000 :
    MixedNaturalRow directData (139 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 139 0 178 (2,44) 1
  · change directData.mixedMaps[139]!.pairNumbers[0]! = 178
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,44) 8 8 3 0 139
      masks002 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[0]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index001 :
    MixedNaturalRow directData (139 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 139 1 1111 (16,39) 1
  · change directData.mixedMaps[139]!.pairNumbers[1]! = 1111
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,39) 2 0 9 8 139
      masks016 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[1]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index002 :
    MixedNaturalRow directData (139 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 139 2 1243 (18,37) 1
  · change directData.mixedMaps[139]!.pairNumbers[2]! = 1243
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,37) 10 8 1 0 139
      masks018 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[2]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index003 :
    MixedNaturalRow directData (139 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 139 3 1179 (17,40) (-1)
  · change directData.mixedMaps[139]!.pairNumbers[3]! = 1179
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,40) 10 0 1 8 139
      masks017 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[3]! = (-1)
    rw [mixed_signs_code139]
    decide
  · exact Or.inr rfl

theorem mixed_row_code139_index004 :
    MixedNaturalRow directData (139 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 139 4 1311 (19,38) (-1)
  · change directData.mixedMaps[139]!.pairNumbers[4]! = 1311
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,38) 2 8 9 0 139
      masks019 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[4]! = (-1)
    rw [mixed_signs_code139]
    decide
  · exact Or.inr rfl

theorem mixed_row_code139_index005 :
    MixedNaturalRow directData (139 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 139 5 1721 (25,46) 1
  · change directData.mixedMaps[139]!.pairNumbers[5]! = 1721
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,46) 10 10 1 2 139
      masks025 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[5]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index006 :
    MixedNaturalRow directData (139 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 139 6 2189 (32,45) 1
  · change directData.mixedMaps[139]!.pairNumbers[6]! = 2189
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,45) 8 10 3 2 139
      masks032 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[6]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index007 :
    MixedNaturalRow directData (139 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 139 7 2497 (37,18) 1
  · change directData.mixedMaps[139]!.pairNumbers[7]! = 2497
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,18) 1 0 10 8 139
      masks037 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[7]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index008 :
    MixedNaturalRow directData (139 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 139 8 2629 (39,16) 1
  · change directData.mixedMaps[139]!.pairNumbers[8]! = 2629
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,16) 9 8 2 0 139
      masks039 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[8]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index009 :
    MixedNaturalRow directData (139 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 139 9 2565 (38,19) (-1)
  · change directData.mixedMaps[139]!.pairNumbers[9]! = 2565
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,19) 9 0 2 8 139
      masks038 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[9]! = (-1)
    rw [mixed_signs_code139]
    decide
  · exact Or.inr rfl

theorem mixed_row_code139_index010 :
    MixedNaturalRow directData (139 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 139 10 2697 (40,17) (-1)
  · change directData.mixedMaps[139]!.pairNumbers[10]! = 2697
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,17) 1 8 10 0 139
      masks040 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[10]! = (-1)
    rw [mixed_signs_code139]
    decide
  · exact Or.inr rfl

theorem mixed_row_code139_index011 :
    MixedNaturalRow directData (139 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 139 11 2950 (44,2) 1
  · change directData.mixedMaps[139]!.pairNumbers[11]! = 2950
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,2) 3 0 8 8 139
      masks044 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[11]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index012 :
    MixedNaturalRow directData (139 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 139 12 3047 (45,32) 1
  · change directData.mixedMaps[139]!.pairNumbers[12]! = 3047
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,32) 3 2 8 10 139
      masks045 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[12]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index013 :
    MixedNaturalRow directData (139 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 139 13 3107 (46,25) 1
  · change directData.mixedMaps[139]!.pairNumbers[13]! = 3107
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,25) 1 2 10 10 139
      masks046 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[13]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index014 :
    MixedNaturalRow directData (139 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 139 14 3347 (49,64) 1
  · change directData.mixedMaps[139]!.pairNumbers[14]! = 3347
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,64) 9 9 2 1 139
      masks049 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[14]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index015 :
    MixedNaturalRow directData (139 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 139 15 3677 (54,59) 1
  · change directData.mixedMaps[139]!.pairNumbers[15]! = 3677
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,59) 3 1 8 9 139
      masks054 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[15]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index016 :
    MixedNaturalRow directData (139 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 139 16 4007 (59,54) 1
  · change directData.mixedMaps[139]!.pairNumbers[16]! = 4007
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,54) 8 9 3 1 139
      masks059 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[16]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_row_code139_index017 :
    MixedNaturalRow directData (139 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 139 17 4337 (64,49) 1
  · change directData.mixedMaps[139]!.pairNumbers[17]! = 4337
    rw [mixed_numbers_code139]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,49) 2 1 9 9 139
      masks064 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[139]!.signs[17]! = 1
    rw [mixed_signs_code139]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code139 :
    ∀ i : Fin ((mixedCoordinates directData).gram 139).dimension,
      MixedRowSound directData (139 : Fin 256) i := by
  apply mixed_rows_of_natural directData 139 18 mixed_dimension_code139
  intro j
  fin_cases j
  · exact mixed_row_code139_index000
  · exact mixed_row_code139_index001
  · exact mixed_row_code139_index002
  · exact mixed_row_code139_index003
  · exact mixed_row_code139_index004
  · exact mixed_row_code139_index005
  · exact mixed_row_code139_index006
  · exact mixed_row_code139_index007
  · exact mixed_row_code139_index008
  · exact mixed_row_code139_index009
  · exact mixed_row_code139_index010
  · exact mixed_row_code139_index011
  · exact mixed_row_code139_index012
  · exact mixed_row_code139_index013
  · exact mixed_row_code139_index014
  · exact mixed_row_code139_index015
  · exact mixed_row_code139_index016
  · exact mixed_row_code139_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
