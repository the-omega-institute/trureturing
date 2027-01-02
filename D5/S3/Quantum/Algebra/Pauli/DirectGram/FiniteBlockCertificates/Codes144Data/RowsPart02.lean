/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart02.holo_row_code146_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code146_index000 :
    HoloNaturalRow directData (146 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 146 0 259 (sortPair 3 64) 1
  · change directData.holoMaps[146]!.pairNumbers[0]! = 259
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 259 (sortPair 3 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 64) 0 8 2 1 146
      masks003 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[0]! = 1
    rw [holo_signs_code146]
    decide
  · exact Or.inl rfl

theorem holo_row_code146_index001 :
    HoloNaturalRow directData (146 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 146 1 996 (sortPair 16 60) 1
  · change directData.holoMaps[146]!.pairNumbers[1]! = 996
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 996 (sortPair 16 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 60) 2 0 0 9 146
      masks016 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[1]! = 1
    rw [holo_signs_code146]
    decide
  · exact Or.inl rfl

theorem holo_row_code146_index002 :
    HoloNaturalRow directData (146 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 146 2 1140 (sortPair 19 57) 1
  · change directData.holoMaps[146]!.pairNumbers[2]! = 1140
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 1140 (sortPair 19 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 57) 2 8 0 1 146
      masks019 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[2]! = 1
    rw [holo_signs_code146]
    decide
  · exact Or.inl rfl

theorem holo_row_code146_index003 :
    HoloNaturalRow directData (146 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 146 3 1093 (sortPair 18 58) (-1)
  · change directData.holoMaps[146]!.pairNumbers[3]! = 1093
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 1093 (sortPair 18 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 58) 10 8 8 1 146
      masks018 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[3]! = (-1)
    rw [holo_signs_code146]
    decide
  · exact Or.inr rfl

theorem holo_row_code146_index004 :
    HoloNaturalRow directData (146 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 146 4 1045 (sortPair 17 59) (-1)
  · change directData.holoMaps[146]!.pairNumbers[4]! = 1045
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 1045 (sortPair 17 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 59) 10 0 8 9 146
      masks017 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[4]! = (-1)
    rw [holo_signs_code146]
    decide
  · exact Or.inr rfl

theorem holo_row_code146_index005 :
    HoloNaturalRow directData (146 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 146 5 1457 (sortPair 26 66) 1
  · change directData.holoMaps[146]!.pairNumbers[5]! = 1457
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 1457 (sortPair 26 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 66) 2 10 0 3 146
      masks026 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[5]! = 1
    rw [holo_signs_code146]
    decide
  · exact Or.inl rfl

theorem holo_row_code146_index006 :
    HoloNaturalRow directData (146 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 146 6 1715 (sortPair 33 65) 1
  · change directData.holoMaps[146]!.pairNumbers[6]! = 1715
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 1715 (sortPair 33 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 65) 0 10 2 3 146
      masks033 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[6]! = 1
    rw [holo_signs_code146]
    decide
  · exact Or.inl rfl

theorem holo_row_code146_index007 :
    HoloNaturalRow directData (146 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 146 7 2008 (sortPair 44 50) (-1)
  · change directData.holoMaps[146]!.pairNumbers[7]! = 2008
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 2008 (sortPair 44 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 50) 3 0 1 9 146
      masks044 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[7]! = (-1)
    rw [holo_signs_code146]
    decide
  · exact Or.inr rfl

theorem holo_row_code146_index008 :
    HoloNaturalRow directData (146 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 146 8 1914 (sortPair 40 54) (-1)
  · change directData.holoMaps[146]!.pairNumbers[8]! = 1914
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 1914 (sortPair 40 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 54) 1 8 3 1 146
      masks040 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[8]! = (-1)
    rw [holo_signs_code146]
    decide
  · exact Or.inr rfl

theorem holo_rows_code146 :
    ∀ i : Fin ((holoCoordinates directData).gram 146).dimension,
      HoloRowSound directData (146 : Fin 256) i := by
  apply holo_rows_of_natural directData 146 9 holo_dimension_code146
  intro j
  fin_cases j
  · exact holo_row_code146_index000
  · exact holo_row_code146_index001
  · exact holo_row_code146_index002
  · exact holo_row_code146_index003
  · exact holo_row_code146_index004
  · exact holo_row_code146_index005
  · exact holo_row_code146_index006
  · exact holo_row_code146_index007
  · exact holo_row_code146_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code146_index000 :
    MixedNaturalRow directData (146 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 146 0 265 (3,64) 1
  · change directData.mixedMaps[146]!.pairNumbers[0]! = 265
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,64) 0 8 2 1 146
      masks003 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[0]! = 1
    rw [mixed_signs_code146]
    decide
  · exact Or.inl rfl

theorem mixed_row_code146_index001 :
    MixedNaturalRow directData (146 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 146 1 1132 (16,60) 1
  · change directData.mixedMaps[146]!.pairNumbers[1]! = 1132
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,60) 2 0 0 9 146
      masks016 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[1]! = 1
    rw [mixed_signs_code146]
    decide
  · exact Or.inl rfl

theorem mixed_row_code146_index002 :
    MixedNaturalRow directData (146 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 146 2 1330 (19,57) 1
  · change directData.mixedMaps[146]!.pairNumbers[2]! = 1330
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,57) 2 8 0 1 146
      masks019 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[2]! = 1
    rw [mixed_signs_code146]
    decide
  · exact Or.inl rfl

theorem mixed_row_code146_index003 :
    MixedNaturalRow directData (146 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 146 3 1264 (18,58) (-1)
  · change directData.mixedMaps[146]!.pairNumbers[3]! = 1264
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,58) 10 8 8 1 146
      masks018 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[3]! = (-1)
    rw [mixed_signs_code146]
    decide
  · exact Or.inr rfl

theorem mixed_row_code146_index004 :
    MixedNaturalRow directData (146 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 146 4 1198 (17,59) (-1)
  · change directData.mixedMaps[146]!.pairNumbers[4]! = 1198
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,59) 10 0 8 9 146
      masks017 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[4]! = (-1)
    rw [mixed_signs_code146]
    decide
  · exact Or.inr rfl

theorem mixed_row_code146_index005 :
    MixedNaturalRow directData (146 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 146 5 1808 (26,66) 1
  · change directData.mixedMaps[146]!.pairNumbers[5]! = 1808
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,66) 2 10 0 3 146
      masks026 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[5]! = 1
    rw [mixed_signs_code146]
    decide
  · exact Or.inl rfl

theorem mixed_row_code146_index006 :
    MixedNaturalRow directData (146 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 146 6 2276 (33,65) 1
  · change directData.mixedMaps[146]!.pairNumbers[6]! = 2276
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,65) 0 10 2 3 146
      masks033 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[6]! = 1
    rw [mixed_signs_code146]
    decide
  · exact Or.inl rfl

theorem mixed_row_code146_index007 :
    MixedNaturalRow directData (146 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 146 7 3838 (57,19) 1
  · change directData.mixedMaps[146]!.pairNumbers[7]! = 3838
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,19) 0 1 2 8 146
      masks057 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[7]! = 1
    rw [mixed_signs_code146]
    decide
  · exact Or.inl rfl

theorem mixed_row_code146_index008 :
    MixedNaturalRow directData (146 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 146 8 4036 (60,16) 1
  · change directData.mixedMaps[146]!.pairNumbers[8]! = 4036
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,16) 0 9 2 0 146
      masks060 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[8]! = 1
    rw [mixed_signs_code146]
    decide
  · exact Or.inl rfl

theorem mixed_row_code146_index009 :
    MixedNaturalRow directData (146 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 146 9 3970 (59,17) (-1)
  · change directData.mixedMaps[146]!.pairNumbers[9]! = 3970
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,17) 8 9 10 0 146
      masks059 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[9]! = (-1)
    rw [mixed_signs_code146]
    decide
  · exact Or.inr rfl

theorem mixed_row_code146_index010 :
    MixedNaturalRow directData (146 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 146 10 3904 (58,18) (-1)
  · change directData.mixedMaps[146]!.pairNumbers[10]! = 3904
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,18) 8 1 10 8 146
      masks058 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[10]! = (-1)
    rw [mixed_signs_code146]
    decide
  · exact Or.inr rfl

theorem mixed_row_code146_index011 :
    MixedNaturalRow directData (146 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 146 11 4291 (64,3) 1
  · change directData.mixedMaps[146]!.pairNumbers[11]! = 4291
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,3) 2 1 0 8 146
      masks064 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[11]! = 1
    rw [mixed_signs_code146]
    decide
  · exact Or.inl rfl

theorem mixed_row_code146_index012 :
    MixedNaturalRow directData (146 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 146 12 4388 (65,33) 1
  · change directData.mixedMaps[146]!.pairNumbers[12]! = 4388
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,33) 2 3 0 10 146
      masks065 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[12]! = 1
    rw [mixed_signs_code146]
    decide
  · exact Or.inl rfl

theorem mixed_row_code146_index013 :
    MixedNaturalRow directData (146 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 146 13 4448 (66,26) 1
  · change directData.mixedMaps[146]!.pairNumbers[13]! = 4448
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,26) 0 3 2 10 146
      masks066 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[13]! = 1
    rw [mixed_signs_code146]
    decide
  · exact Or.inl rfl

theorem mixed_row_code146_index014 :
    MixedNaturalRow directData (146 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 146 14 3394 (50,44) (-1)
  · change directData.mixedMaps[146]!.pairNumbers[14]! = 3394
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,44) 1 9 3 0 146
      masks050 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[14]! = (-1)
    rw [mixed_signs_code146]
    decide
  · exact Or.inr rfl

theorem mixed_row_code146_index015 :
    MixedNaturalRow directData (146 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 146 15 3658 (54,40) (-1)
  · change directData.mixedMaps[146]!.pairNumbers[15]! = 3658
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,40) 3 1 1 8 146
      masks054 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[15]! = (-1)
    rw [mixed_signs_code146]
    decide
  · exact Or.inr rfl

theorem mixed_row_code146_index016 :
    MixedNaturalRow directData (146 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 146 16 2734 (40,54) (-1)
  · change directData.mixedMaps[146]!.pairNumbers[16]! = 2734
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,54) 1 8 3 1 146
      masks040 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[16]! = (-1)
    rw [mixed_signs_code146]
    decide
  · exact Or.inr rfl

theorem mixed_row_code146_index017 :
    MixedNaturalRow directData (146 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 146 17 2998 (44,50) (-1)
  · change directData.mixedMaps[146]!.pairNumbers[17]! = 2998
    rw [mixed_numbers_code146]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,50) 3 0 1 9 146
      masks044 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[146]!.signs[17]! = (-1)
    rw [mixed_signs_code146]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code146 :
    ∀ i : Fin ((mixedCoordinates directData).gram 146).dimension,
      MixedRowSound directData (146 : Fin 256) i := by
  apply mixed_rows_of_natural directData 146 18 mixed_dimension_code146
  intro j
  fin_cases j
  · exact mixed_row_code146_index000
  · exact mixed_row_code146_index001
  · exact mixed_row_code146_index002
  · exact mixed_row_code146_index003
  · exact mixed_row_code146_index004
  · exact mixed_row_code146_index005
  · exact mixed_row_code146_index006
  · exact mixed_row_code146_index007
  · exact mixed_row_code146_index008
  · exact mixed_row_code146_index009
  · exact mixed_row_code146_index010
  · exact mixed_row_code146_index011
  · exact mixed_row_code146_index012
  · exact mixed_row_code146_index013
  · exact mixed_row_code146_index014
  · exact mixed_row_code146_index015
  · exact mixed_row_code146_index016
  · exact mixed_row_code146_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
