/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart08.holo_row_code026_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code026_index000 :
    HoloNaturalRow directData (26 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 26 0 130 (sortPair 1 64) 1
  · change directData.holoMaps[26]!.pairNumbers[0]! = 130
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 130 (sortPair 1 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 64) 8 0 2 1 26
      masks001 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[0]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index001 :
    HoloNaturalRow directData (26 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 26 1 994 (sortPair 16 58) 1
  · change directData.holoMaps[26]!.pairNumbers[1]! = 994
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 994 (sortPair 16 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 58) 2 0 8 1 26
      masks016 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[1]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index002 :
    HoloNaturalRow directData (26 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 26 2 1043 (sortPair 17 57) 1
  · change directData.holoMaps[26]!.pairNumbers[2]! = 1043
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 1043 (sortPair 17 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 57) 10 0 0 1 26
      masks017 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[2]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index003 :
    HoloNaturalRow directData (26 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 26 3 1095 (sortPair 18 60) 1
  · change directData.holoMaps[26]!.pairNumbers[3]! = 1095
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 1095 (sortPair 18 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 60) 10 8 0 9 26
      masks018 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[3]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index004 :
    HoloNaturalRow directData (26 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 26 4 1142 (sortPair 19 59) 1
  · change directData.holoMaps[26]!.pairNumbers[4]! = 1142
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 1142 (sortPair 19 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 59) 2 8 8 9 26
      masks019 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[4]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index005 :
    HoloNaturalRow directData (26 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 26 5 1374 (sortPair 24 66) 1
  · change directData.holoMaps[26]!.pairNumbers[5]! = 1374
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 1374 (sortPair 24 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 66) 10 2 0 3 26
      masks024 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[5]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index006 :
    HoloNaturalRow directData (26 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 26 6 1646 (sortPair 31 65) 1
  · change directData.holoMaps[26]!.pairNumbers[6]! = 1646
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 1646 (sortPair 31 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 65) 8 2 2 3 26
      masks031 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[6]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index007 :
    HoloNaturalRow directData (26 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 26 7 2006 (sortPair 44 48) (-1)
  · change directData.holoMaps[26]!.pairNumbers[7]! = 2006
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 2006 (sortPair 44 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 48) 3 0 9 1 26
      masks044 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[7]! = (-1)
    rw [holo_signs_code026]
    decide
  · exact Or.inr rfl

theorem holo_row_code026_index008 :
    HoloNaturalRow directData (26 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 26 8 1859 (sortPair 38 54) (-1)
  · change directData.holoMaps[26]!.pairNumbers[8]! = 1859
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 1859 (sortPair 38 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 54) 9 0 3 1 26
      masks038 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[8]! = (-1)
    rw [holo_signs_code026]
    decide
  · exact Or.inr rfl

theorem holo_rows_code026 :
    ∀ i : Fin ((holoCoordinates directData).gram 26).dimension,
      HoloRowSound directData (26 : Fin 256) i := by
  apply holo_rows_of_natural directData 26 9 holo_dimension_code026
  intro j
  fin_cases j
  · exact holo_row_code026_index000
  · exact holo_row_code026_index001
  · exact holo_row_code026_index002
  · exact holo_row_code026_index003
  · exact holo_row_code026_index004
  · exact holo_row_code026_index005
  · exact holo_row_code026_index006
  · exact holo_row_code026_index007
  · exact holo_row_code026_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code026_index000 :
    MixedNaturalRow directData (26 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 26 0 131 (1,64) 1
  · change directData.mixedMaps[26]!.pairNumbers[0]! = 131
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,64) 8 0 2 1 26
      masks001 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[0]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index001 :
    MixedNaturalRow directData (26 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 26 1 1130 (16,58) 1
  · change directData.mixedMaps[26]!.pairNumbers[1]! = 1130
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,58) 2 0 8 1 26
      masks016 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[1]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index002 :
    MixedNaturalRow directData (26 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 26 2 1196 (17,57) 1
  · change directData.mixedMaps[26]!.pairNumbers[2]! = 1196
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,57) 10 0 0 1 26
      masks017 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[2]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index003 :
    MixedNaturalRow directData (26 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 26 3 1266 (18,60) 1
  · change directData.mixedMaps[26]!.pairNumbers[3]! = 1266
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,60) 10 8 0 9 26
      masks018 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[3]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index004 :
    MixedNaturalRow directData (26 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 26 4 1332 (19,59) 1
  · change directData.mixedMaps[26]!.pairNumbers[4]! = 1332
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,59) 2 8 8 9 26
      masks019 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[4]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index005 :
    MixedNaturalRow directData (26 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 26 5 1674 (24,66) 1
  · change directData.mixedMaps[26]!.pairNumbers[5]! = 1674
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,66) 10 2 0 3 26
      masks024 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[5]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index006 :
    MixedNaturalRow directData (26 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 26 6 2142 (31,65) 1
  · change directData.mixedMaps[26]!.pairNumbers[6]! = 2142
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,65) 8 2 2 3 26
      masks031 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[6]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index007 :
    MixedNaturalRow directData (26 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 26 7 3836 (57,17) 1
  · change directData.mixedMaps[26]!.pairNumbers[7]! = 3836
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,17) 0 1 10 0 26
      masks057 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[7]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index008 :
    MixedNaturalRow directData (26 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 26 8 3902 (58,16) 1
  · change directData.mixedMaps[26]!.pairNumbers[8]! = 3902
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,16) 8 1 2 0 26
      masks058 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[8]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index009 :
    MixedNaturalRow directData (26 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 26 9 3972 (59,19) 1
  · change directData.mixedMaps[26]!.pairNumbers[9]! = 3972
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,19) 8 9 2 8 26
      masks059 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[9]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index010 :
    MixedNaturalRow directData (26 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 26 10 4038 (60,18) 1
  · change directData.mixedMaps[26]!.pairNumbers[10]! = 4038
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,18) 0 9 10 8 26
      masks060 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[10]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index011 :
    MixedNaturalRow directData (26 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 26 11 4289 (64,1) 1
  · change directData.mixedMaps[26]!.pairNumbers[11]! = 4289
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,1) 2 1 8 0 26
      masks064 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[11]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index012 :
    MixedNaturalRow directData (26 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 26 12 4386 (65,31) 1
  · change directData.mixedMaps[26]!.pairNumbers[12]! = 4386
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,31) 2 3 8 2 26
      masks065 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[12]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index013 :
    MixedNaturalRow directData (26 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 26 13 4446 (66,24) 1
  · change directData.mixedMaps[26]!.pairNumbers[13]! = 4446
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,24) 0 3 10 2 26
      masks066 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[13]! = 1
    rw [mixed_signs_code026]
    decide
  · exact Or.inl rfl

theorem mixed_row_code026_index014 :
    MixedNaturalRow directData (26 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 26 14 3260 (48,44) (-1)
  · change directData.mixedMaps[26]!.pairNumbers[14]! = 3260
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,44) 9 1 3 0 26
      masks048 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[14]! = (-1)
    rw [mixed_signs_code026]
    decide
  · exact Or.inr rfl

theorem mixed_row_code026_index015 :
    MixedNaturalRow directData (26 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 26 15 3656 (54,38) (-1)
  · change directData.mixedMaps[26]!.pairNumbers[15]! = 3656
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,38) 3 1 9 0 26
      masks054 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[15]! = (-1)
    rw [mixed_signs_code026]
    decide
  · exact Or.inr rfl

theorem mixed_row_code026_index016 :
    MixedNaturalRow directData (26 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 26 16 2600 (38,54) (-1)
  · change directData.mixedMaps[26]!.pairNumbers[16]! = 2600
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,54) 9 0 3 1 26
      masks038 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[16]! = (-1)
    rw [mixed_signs_code026]
    decide
  · exact Or.inr rfl

theorem mixed_row_code026_index017 :
    MixedNaturalRow directData (26 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 26 17 2996 (44,48) (-1)
  · change directData.mixedMaps[26]!.pairNumbers[17]! = 2996
    rw [mixed_numbers_code026]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,48) 3 0 9 1 26
      masks044 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[26]!.signs[17]! = (-1)
    rw [mixed_signs_code026]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code026 :
    ∀ i : Fin ((mixedCoordinates directData).gram 26).dimension,
      MixedRowSound directData (26 : Fin 256) i := by
  apply mixed_rows_of_natural directData 26 18 mixed_dimension_code026
  intro j
  fin_cases j
  · exact mixed_row_code026_index000
  · exact mixed_row_code026_index001
  · exact mixed_row_code026_index002
  · exact mixed_row_code026_index003
  · exact mixed_row_code026_index004
  · exact mixed_row_code026_index005
  · exact mixed_row_code026_index006
  · exact mixed_row_code026_index007
  · exact mixed_row_code026_index008
  · exact mixed_row_code026_index009
  · exact mixed_row_code026_index010
  · exact mixed_row_code026_index011
  · exact mixed_row_code026_index012
  · exact mixed_row_code026_index013
  · exact mixed_row_code026_index014
  · exact mixed_row_code026_index015
  · exact mixed_row_code026_index016
  · exact mixed_row_code026_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
