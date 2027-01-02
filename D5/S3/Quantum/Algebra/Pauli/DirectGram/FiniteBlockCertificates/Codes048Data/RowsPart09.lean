/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart09
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart09.holo_row_code057_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code057_index000 :
    HoloNaturalRow directData (57 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 57 0 122 (sortPair 1 56) 1
  · change directData.holoMaps[57]!.pairNumbers[0]! = 122
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 122 (sortPair 1 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 56) 8 0 1 3 57
      masks001 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[0]! = 1
    rw [holo_signs_code057]
    decide
  · exact Or.inl rfl

theorem holo_row_code057_index001 :
    HoloNaturalRow directData (57 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 57 1 1593 (sortPair 30 48) 1
  · change directData.holoMaps[57]!.pairNumbers[1]! = 1593
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1593 (sortPair 30 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 48) 0 2 9 1 57
      masks030 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[1]! = 1
    rw [holo_signs_code057]
    decide
  · exact Or.inl rfl

theorem holo_row_code057_index002 :
    HoloNaturalRow directData (57 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 57 2 1628 (sortPair 31 47) 1
  · change directData.holoMaps[57]!.pairNumbers[2]! = 1628
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1628 (sortPair 31 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 47) 8 2 1 1 57
      masks031 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[2]! = 1
    rw [holo_signs_code057]
    decide
  · exact Or.inl rfl

theorem holo_row_code057_index003 :
    HoloNaturalRow directData (57 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 57 3 1666 (sortPair 32 50) 1
  · change directData.holoMaps[57]!.pairNumbers[3]! = 1666
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1666 (sortPair 32 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 50) 8 10 1 9 57
      masks032 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[3]! = 1
    rw [holo_signs_code057]
    decide
  · exact Or.inl rfl

theorem holo_row_code057_index004 :
    HoloNaturalRow directData (57 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 57 4 1699 (sortPair 33 49) 1
  · change directData.holoMaps[57]!.pairNumbers[4]! = 1699
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1699 (sortPair 33 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 49) 0 10 9 9 57
      masks033 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[4]! = 1
    rw [holo_signs_code057]
    decide
  · exact Or.inl rfl

theorem holo_row_code057_index005 :
    HoloNaturalRow directData (57 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 57 5 1362 (sortPair 24 54) (-1)
  · change directData.holoMaps[57]!.pairNumbers[5]! = 1362
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1362 (sortPair 24 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 54) 10 2 3 1 57
      masks024 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[5]! = (-1)
    rw [holo_signs_code057]
    decide
  · exact Or.inr rfl

theorem holo_row_code057_index006 :
    HoloNaturalRow directData (57 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 57 6 1041 (sortPair 17 55) (-1)
  · change directData.holoMaps[57]!.pairNumbers[6]! = 1041
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1041 (sortPair 17 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 55) 10 0 3 3 57
      masks017 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[6]! = (-1)
    rw [holo_signs_code057]
    decide
  · exact Or.inr rfl

theorem holo_row_code057_index007 :
    HoloNaturalRow directData (57 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 57 7 1871 (sortPair 38 66) (-1)
  · change directData.holoMaps[57]!.pairNumbers[7]! = 1871
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1871 (sortPair 38 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 66) 9 0 0 3 57
      masks038 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[7]! = (-1)
    rw [holo_signs_code057]
    decide
  · exact Or.inr rfl

theorem holo_row_code057_index008 :
    HoloNaturalRow directData (57 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 57 8 2059 (sortPair 46 58) (-1)
  · change directData.holoMaps[57]!.pairNumbers[8]! = 2059
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 2059 (sortPair 46 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 58) 1 2 8 1 57
      masks046 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[8]! = (-1)
    rw [holo_signs_code057]
    decide
  · exact Or.inr rfl

theorem holo_rows_code057 :
    ∀ i : Fin ((holoCoordinates directData).gram 57).dimension,
      HoloRowSound directData (57 : Fin 256) i := by
  apply holo_rows_of_natural directData 57 9 holo_dimension_code057
  intro j
  fin_cases j
  · exact holo_row_code057_index000
  · exact holo_row_code057_index001
  · exact holo_row_code057_index002
  · exact holo_row_code057_index003
  · exact holo_row_code057_index004
  · exact holo_row_code057_index005
  · exact holo_row_code057_index006
  · exact holo_row_code057_index007
  · exact holo_row_code057_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code057_index000 :
    MixedNaturalRow directData (57 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 57 0 123 (1,56) 1
  · change directData.mixedMaps[57]!.pairNumbers[0]! = 123
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,56) 8 0 1 3 57
      masks001 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[0]! = 1
    rw [mixed_signs_code057]
    decide
  · exact Or.inl rfl

theorem mixed_row_code057_index001 :
    MixedNaturalRow directData (57 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 57 1 2058 (30,48) 1
  · change directData.mixedMaps[57]!.pairNumbers[1]! = 2058
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,48) 0 2 9 1 57
      masks030 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[1]! = 1
    rw [mixed_signs_code057]
    decide
  · exact Or.inl rfl

theorem mixed_row_code057_index002 :
    MixedNaturalRow directData (57 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 57 2 2124 (31,47) 1
  · change directData.mixedMaps[57]!.pairNumbers[2]! = 2124
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,47) 8 2 1 1 57
      masks031 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[2]! = 1
    rw [mixed_signs_code057]
    decide
  · exact Or.inl rfl

theorem mixed_row_code057_index003 :
    MixedNaturalRow directData (57 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 57 3 2194 (32,50) 1
  · change directData.mixedMaps[57]!.pairNumbers[3]! = 2194
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,50) 8 10 1 9 57
      masks032 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[3]! = 1
    rw [mixed_signs_code057]
    decide
  · exact Or.inl rfl

theorem mixed_row_code057_index004 :
    MixedNaturalRow directData (57 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 57 4 2260 (33,49) 1
  · change directData.mixedMaps[57]!.pairNumbers[4]! = 2260
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,49) 0 10 9 9 57
      masks033 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[4]! = 1
    rw [mixed_signs_code057]
    decide
  · exact Or.inl rfl

theorem mixed_row_code057_index005 :
    MixedNaturalRow directData (57 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 57 5 1662 (24,54) (-1)
  · change directData.mixedMaps[57]!.pairNumbers[5]! = 1662
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,54) 10 2 3 1 57
      masks024 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[5]! = (-1)
    rw [mixed_signs_code057]
    decide
  · exact Or.inr rfl

theorem mixed_row_code057_index006 :
    MixedNaturalRow directData (57 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 57 6 1194 (17,55) (-1)
  · change directData.mixedMaps[57]!.pairNumbers[6]! = 1194
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,55) 10 0 3 3 57
      masks017 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[6]! = (-1)
    rw [mixed_signs_code057]
    decide
  · exact Or.inr rfl

theorem mixed_row_code057_index007 :
    MixedNaturalRow directData (57 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 57 7 3180 (47,31) 1
  · change directData.mixedMaps[57]!.pairNumbers[7]! = 3180
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,31) 1 1 8 2 57
      masks047 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[7]! = 1
    rw [mixed_signs_code057]
    decide
  · exact Or.inl rfl

theorem mixed_row_code057_index008 :
    MixedNaturalRow directData (57 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 57 8 3246 (48,30) 1
  · change directData.mixedMaps[57]!.pairNumbers[8]! = 3246
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,30) 9 1 0 2 57
      masks048 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[8]! = 1
    rw [mixed_signs_code057]
    decide
  · exact Or.inl rfl

theorem mixed_row_code057_index009 :
    MixedNaturalRow directData (57 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 57 9 3316 (49,33) 1
  · change directData.mixedMaps[57]!.pairNumbers[9]! = 3316
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,33) 9 9 0 10 57
      masks049 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[9]! = 1
    rw [mixed_signs_code057]
    decide
  · exact Or.inl rfl

theorem mixed_row_code057_index010 :
    MixedNaturalRow directData (57 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 57 10 3382 (50,32) 1
  · change directData.mixedMaps[57]!.pairNumbers[10]! = 3382
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,32) 1 9 8 10 57
      masks050 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[10]! = 1
    rw [mixed_signs_code057]
    decide
  · exact Or.inl rfl

theorem mixed_row_code057_index011 :
    MixedNaturalRow directData (57 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 57 11 3753 (56,1) 1
  · change directData.mixedMaps[57]!.pairNumbers[11]! = 3753
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,1) 1 3 8 0 57
      masks056 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[11]! = 1
    rw [mixed_signs_code057]
    decide
  · exact Or.inl rfl

theorem mixed_row_code057_index012 :
    MixedNaturalRow directData (57 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 57 12 3702 (55,17) (-1)
  · change directData.mixedMaps[57]!.pairNumbers[12]! = 3702
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,17) 3 3 10 0 57
      masks055 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[12]! = (-1)
    rw [mixed_signs_code057]
    decide
  · exact Or.inr rfl

theorem mixed_row_code057_index013 :
    MixedNaturalRow directData (57 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 57 13 3642 (54,24) (-1)
  · change directData.mixedMaps[57]!.pairNumbers[13]! = 3642
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,24) 3 1 10 2 57
      masks054 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[13]! = (-1)
    rw [mixed_signs_code057]
    decide
  · exact Or.inr rfl

theorem mixed_row_code057_index014 :
    MixedNaturalRow directData (57 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 57 14 2612 (38,66) (-1)
  · change directData.mixedMaps[57]!.pairNumbers[14]! = 2612
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,66) 9 0 0 3 57
      masks038 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[14]! = (-1)
    rw [mixed_signs_code057]
    decide
  · exact Or.inr rfl

theorem mixed_row_code057_index015 :
    MixedNaturalRow directData (57 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 57 15 3140 (46,58) (-1)
  · change directData.mixedMaps[57]!.pairNumbers[15]! = 3140
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,58) 1 2 8 1 57
      masks046 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[15]! = (-1)
    rw [mixed_signs_code057]
    decide
  · exact Or.inr rfl

theorem mixed_row_code057_index016 :
    MixedNaturalRow directData (57 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 57 16 3932 (58,46) (-1)
  · change directData.mixedMaps[57]!.pairNumbers[16]! = 3932
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,46) 8 1 1 2 57
      masks058 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[16]! = (-1)
    rw [mixed_signs_code057]
    decide
  · exact Or.inr rfl

theorem mixed_row_code057_index017 :
    MixedNaturalRow directData (57 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 57 17 4460 (66,38) (-1)
  · change directData.mixedMaps[57]!.pairNumbers[17]! = 4460
    rw [mixed_numbers_code057]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,38) 0 3 9 0 57
      masks066 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[57]!.signs[17]! = (-1)
    rw [mixed_signs_code057]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code057 :
    ∀ i : Fin ((mixedCoordinates directData).gram 57).dimension,
      MixedRowSound directData (57 : Fin 256) i := by
  apply mixed_rows_of_natural directData 57 18 mixed_dimension_code057
  intro j
  fin_cases j
  · exact mixed_row_code057_index000
  · exact mixed_row_code057_index001
  · exact mixed_row_code057_index002
  · exact mixed_row_code057_index003
  · exact mixed_row_code057_index004
  · exact mixed_row_code057_index005
  · exact mixed_row_code057_index006
  · exact mixed_row_code057_index007
  · exact mixed_row_code057_index008
  · exact mixed_row_code057_index009
  · exact mixed_row_code057_index010
  · exact mixed_row_code057_index011
  · exact mixed_row_code057_index012
  · exact mixed_row_code057_index013
  · exact mixed_row_code057_index014
  · exact mixed_row_code057_index015
  · exact mixed_row_code057_index016
  · exact mixed_row_code057_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
