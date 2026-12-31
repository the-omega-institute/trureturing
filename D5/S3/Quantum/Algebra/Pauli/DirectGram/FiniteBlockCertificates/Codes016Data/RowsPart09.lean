/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart09
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart09.holo_row_code027_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code027_index000 :
    HoloNaturalRow directData (27 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 27 0 120 (sortPair 1 54) 1
  · change directData.holoMaps[27]!.pairNumbers[0]! = 120
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 120 (sortPair 1 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 54) 8 0 3 1 27
      masks001 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[0]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index001 :
    HoloNaturalRow directData (27 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 27 1 984 (sortPair 16 48) 1
  · change directData.holoMaps[27]!.pairNumbers[1]! = 984
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 984 (sortPair 16 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 48) 2 0 9 1 27
      masks016 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[1]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index002 :
    HoloNaturalRow directData (27 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 27 2 1033 (sortPair 17 47) 1
  · change directData.holoMaps[27]!.pairNumbers[2]! = 1033
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 1033 (sortPair 17 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 47) 10 0 1 1 27
      masks017 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[2]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index003 :
    HoloNaturalRow directData (27 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 27 3 1085 (sortPair 18 50) 1
  · change directData.holoMaps[27]!.pairNumbers[3]! = 1085
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 1085 (sortPair 18 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 50) 10 8 1 9 27
      masks018 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[3]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index004 :
    HoloNaturalRow directData (27 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 27 4 1132 (sortPair 19 49) 1
  · change directData.holoMaps[27]!.pairNumbers[4]! = 1132
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 1132 (sortPair 19 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 49) 2 8 9 9 27
      masks019 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[4]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index005 :
    HoloNaturalRow directData (27 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 27 5 1364 (sortPair 24 56) 1
  · change directData.holoMaps[27]!.pairNumbers[5]! = 1364
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 1364 (sortPair 24 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 56) 10 2 1 3 27
      masks024 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[5]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index006 :
    HoloNaturalRow directData (27 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 27 6 1636 (sortPair 31 55) 1
  · change directData.holoMaps[27]!.pairNumbers[6]! = 1636
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 1636 (sortPair 31 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 55) 8 2 3 3 27
      masks031 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[6]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index007 :
    HoloNaturalRow directData (27 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 27 7 1869 (sortPair 38 64) (-1)
  · change directData.holoMaps[27]!.pairNumbers[7]! = 1869
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 1869 (sortPair 38 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 64) 9 0 2 1 27
      masks038 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[7]! = (-1)
    rw [holo_signs_code027]
    decide
  · exact Or.inr rfl

theorem holo_row_code027_index008 :
    HoloNaturalRow directData (27 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 27 8 2016 (sortPair 44 58) (-1)
  · change directData.holoMaps[27]!.pairNumbers[8]! = 2016
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 2016 (sortPair 44 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 58) 3 0 8 1 27
      masks044 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[8]! = (-1)
    rw [holo_signs_code027]
    decide
  · exact Or.inr rfl

theorem holo_rows_code027 :
    ∀ i : Fin ((holoCoordinates directData).gram 27).dimension,
      HoloRowSound directData (27 : Fin 256) i := by
  apply holo_rows_of_natural directData 27 9 holo_dimension_code027
  intro j
  fin_cases j
  · exact holo_row_code027_index000
  · exact holo_row_code027_index001
  · exact holo_row_code027_index002
  · exact holo_row_code027_index003
  · exact holo_row_code027_index004
  · exact holo_row_code027_index005
  · exact holo_row_code027_index006
  · exact holo_row_code027_index007
  · exact holo_row_code027_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code027_index000 :
    MixedNaturalRow directData (27 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 27 0 121 (1,54) 1
  · change directData.mixedMaps[27]!.pairNumbers[0]! = 121
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,54) 8 0 3 1 27
      masks001 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[0]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index001 :
    MixedNaturalRow directData (27 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 27 1 1120 (16,48) 1
  · change directData.mixedMaps[27]!.pairNumbers[1]! = 1120
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,48) 2 0 9 1 27
      masks016 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[1]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index002 :
    MixedNaturalRow directData (27 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 27 2 1186 (17,47) 1
  · change directData.mixedMaps[27]!.pairNumbers[2]! = 1186
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,47) 10 0 1 1 27
      masks017 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[2]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index003 :
    MixedNaturalRow directData (27 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 27 3 1256 (18,50) 1
  · change directData.mixedMaps[27]!.pairNumbers[3]! = 1256
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,50) 10 8 1 9 27
      masks018 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[3]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index004 :
    MixedNaturalRow directData (27 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 27 4 1322 (19,49) 1
  · change directData.mixedMaps[27]!.pairNumbers[4]! = 1322
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,49) 2 8 9 9 27
      masks019 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[4]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index005 :
    MixedNaturalRow directData (27 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 27 5 1664 (24,56) 1
  · change directData.mixedMaps[27]!.pairNumbers[5]! = 1664
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,56) 10 2 1 3 27
      masks024 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[5]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index006 :
    MixedNaturalRow directData (27 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 27 6 2132 (31,55) 1
  · change directData.mixedMaps[27]!.pairNumbers[6]! = 2132
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,55) 8 2 3 3 27
      masks031 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[6]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index007 :
    MixedNaturalRow directData (27 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 27 7 3166 (47,17) 1
  · change directData.mixedMaps[27]!.pairNumbers[7]! = 3166
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,17) 1 1 10 0 27
      masks047 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[7]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index008 :
    MixedNaturalRow directData (27 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 27 8 3232 (48,16) 1
  · change directData.mixedMaps[27]!.pairNumbers[8]! = 3232
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,16) 9 1 2 0 27
      masks048 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[8]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index009 :
    MixedNaturalRow directData (27 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 27 9 3302 (49,19) 1
  · change directData.mixedMaps[27]!.pairNumbers[9]! = 3302
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,19) 9 9 2 8 27
      masks049 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[9]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index010 :
    MixedNaturalRow directData (27 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 27 10 3368 (50,18) 1
  · change directData.mixedMaps[27]!.pairNumbers[10]! = 3368
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,18) 1 9 10 8 27
      masks050 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[10]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index011 :
    MixedNaturalRow directData (27 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 27 11 3619 (54,1) 1
  · change directData.mixedMaps[27]!.pairNumbers[11]! = 3619
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,1) 3 1 8 0 27
      masks054 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[11]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index012 :
    MixedNaturalRow directData (27 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 27 12 3716 (55,31) 1
  · change directData.mixedMaps[27]!.pairNumbers[12]! = 3716
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,31) 3 3 8 2 27
      masks055 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[12]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index013 :
    MixedNaturalRow directData (27 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 27 13 3776 (56,24) 1
  · change directData.mixedMaps[27]!.pairNumbers[13]! = 3776
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,24) 1 3 10 2 27
      masks056 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[13]! = 1
    rw [mixed_signs_code027]
    decide
  · exact Or.inl rfl

theorem mixed_row_code027_index014 :
    MixedNaturalRow directData (27 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 27 14 2610 (38,64) (-1)
  · change directData.mixedMaps[27]!.pairNumbers[14]! = 2610
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,64) 9 0 2 1 27
      masks038 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[14]! = (-1)
    rw [mixed_signs_code027]
    decide
  · exact Or.inr rfl

theorem mixed_row_code027_index015 :
    MixedNaturalRow directData (27 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 27 15 3006 (44,58) (-1)
  · change directData.mixedMaps[27]!.pairNumbers[15]! = 3006
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,58) 3 0 8 1 27
      masks044 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[15]! = (-1)
    rw [mixed_signs_code027]
    decide
  · exact Or.inr rfl

theorem mixed_row_code027_index016 :
    MixedNaturalRow directData (27 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 27 16 3930 (58,44) (-1)
  · change directData.mixedMaps[27]!.pairNumbers[16]! = 3930
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,44) 8 1 3 0 27
      masks058 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[16]! = (-1)
    rw [mixed_signs_code027]
    decide
  · exact Or.inr rfl

theorem mixed_row_code027_index017 :
    MixedNaturalRow directData (27 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 27 17 4326 (64,38) (-1)
  · change directData.mixedMaps[27]!.pairNumbers[17]! = 4326
    rw [mixed_numbers_code027]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,38) 2 1 9 0 27
      masks064 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[27]!.signs[17]! = (-1)
    rw [mixed_signs_code027]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code027 :
    ∀ i : Fin ((mixedCoordinates directData).gram 27).dimension,
      MixedRowSound directData (27 : Fin 256) i := by
  apply mixed_rows_of_natural directData 27 18 mixed_dimension_code027
  intro j
  fin_cases j
  · exact mixed_row_code027_index000
  · exact mixed_row_code027_index001
  · exact mixed_row_code027_index002
  · exact mixed_row_code027_index003
  · exact mixed_row_code027_index004
  · exact mixed_row_code027_index005
  · exact mixed_row_code027_index006
  · exact mixed_row_code027_index007
  · exact mixed_row_code027_index008
  · exact mixed_row_code027_index009
  · exact mixed_row_code027_index010
  · exact mixed_row_code027_index011
  · exact mixed_row_code027_index012
  · exact mixed_row_code027_index013
  · exact mixed_row_code027_index014
  · exact mixed_row_code027_index015
  · exact mixed_row_code027_index016
  · exact mixed_row_code027_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
