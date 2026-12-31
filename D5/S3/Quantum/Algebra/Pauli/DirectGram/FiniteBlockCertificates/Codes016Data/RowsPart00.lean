/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart00.holo_row_code018_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code018_index000 :
    HoloNaturalRow directData (18 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 18 0 64 (sortPair 0 64) 1
  · change directData.holoMaps[18]!.pairNumbers[0]! = 64
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 64 (sortPair 0 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 64) 0 0 2 1 18
      masks000 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[0]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index001 :
    HoloNaturalRow directData (18 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 18 1 993 (sortPair 16 57) 1
  · change directData.holoMaps[18]!.pairNumbers[1]! = 993
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 993 (sortPair 16 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 57) 2 0 0 1 18
      masks016 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[1]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index002 :
    HoloNaturalRow directData (18 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 18 2 1044 (sortPair 17 58) 1
  · change directData.holoMaps[18]!.pairNumbers[2]! = 1044
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1044 (sortPair 17 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 58) 10 0 8 1 18
      masks017 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[2]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index003 :
    HoloNaturalRow directData (18 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 18 3 1094 (sortPair 18 59) 1
  · change directData.holoMaps[18]!.pairNumbers[3]! = 1094
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1094 (sortPair 18 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 59) 10 8 8 9 18
      masks018 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[3]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index004 :
    HoloNaturalRow directData (18 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 18 4 1143 (sortPair 19 60) 1
  · change directData.holoMaps[18]!.pairNumbers[4]! = 1143
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1143 (sortPair 19 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 60) 2 8 0 9 18
      masks019 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[4]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index005 :
    HoloNaturalRow directData (18 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 18 5 1191 (sortPair 20 61) 1
  · change directData.holoMaps[18]!.pairNumbers[5]! = 1191
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1191 (sortPair 20 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 61) 6 0 4 1 18
      masks020 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[5]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index006 :
    HoloNaturalRow directData (18 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 18 6 1238 (sortPair 21 62) 1
  · change directData.holoMaps[18]!.pairNumbers[6]! = 1238
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1238 (sortPair 21 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 62) 6 4 4 5 18
      masks021 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[6]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index007 :
    HoloNaturalRow directData (18 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 18 7 1284 (sortPair 22 63) 1
  · change directData.holoMaps[18]!.pairNumbers[7]! = 1284
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1284 (sortPair 22 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 63) 2 4 0 5 18
      masks022 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[7]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index008 :
    HoloNaturalRow directData (18 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 18 8 1331 (sortPair 23 66) 1
  · change directData.holoMaps[18]!.pairNumbers[8]! = 1331
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1331 (sortPair 23 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 66) 2 2 0 3 18
      masks023 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[8]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index009 :
    HoloNaturalRow directData (18 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 18 9 1610 (sortPair 30 65) 1
  · change directData.holoMaps[18]!.pairNumbers[9]! = 1610
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1610 (sortPair 30 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 65) 0 2 2 3 18
      masks030 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[9]! = 1
    rw [holo_signs_code018]
    decide
  · exact Or.inl rfl

theorem holo_row_code018_index010 :
    HoloNaturalRow directData (18 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 18 10 2005 (sortPair 44 47) (-1)
  · change directData.holoMaps[18]!.pairNumbers[10]! = 2005
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 2005 (sortPair 44 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 47) 3 0 1 1 18
      masks044 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[10]! = (-1)
    rw [holo_signs_code018]
    decide
  · exact Or.inr rfl

theorem holo_row_code018_index011 :
    HoloNaturalRow directData (18 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 18 11 1830 (sortPair 37 54) (-1)
  · change directData.holoMaps[18]!.pairNumbers[11]! = 1830
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 1830 (sortPair 37 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 54) 1 0 3 1 18
      masks037 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[11]! = (-1)
    rw [holo_signs_code018]
    decide
  · exact Or.inr rfl

theorem holo_row_code018_index012 :
    HoloNaturalRow directData (18 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 18 12 2056 (sortPair 46 55) (-1)
  · change directData.holoMaps[18]!.pairNumbers[12]! = 2056
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 2056 (sortPair 46 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 55) 1 2 3 3 18
      masks046 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[12]! = (-1)
    rw [holo_signs_code018]
    decide
  · exact Or.inr rfl

theorem holo_row_code018_index013 :
    HoloNaturalRow directData (18 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 18 13 2036 (sortPair 45 56) (-1)
  · change directData.holoMaps[18]!.pairNumbers[13]! = 2036
    rw [holo_numbers_code018]
    decide
  · exact row_decode_of_list_query directData 2036 (sortPair 45 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 56) 3 2 1 3 18
      masks045 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[18]!.signs[13]! = (-1)
    rw [holo_signs_code018]
    decide
  · exact Or.inr rfl

theorem holo_rows_code018 :
    ∀ i : Fin ((holoCoordinates directData).gram 18).dimension,
      HoloRowSound directData (18 : Fin 256) i := by
  apply holo_rows_of_natural directData 18 14 holo_dimension_code018
  intro j
  fin_cases j
  · exact holo_row_code018_index000
  · exact holo_row_code018_index001
  · exact holo_row_code018_index002
  · exact holo_row_code018_index003
  · exact holo_row_code018_index004
  · exact holo_row_code018_index005
  · exact holo_row_code018_index006
  · exact holo_row_code018_index007
  · exact holo_row_code018_index008
  · exact holo_row_code018_index009
  · exact holo_row_code018_index010
  · exact holo_row_code018_index011
  · exact holo_row_code018_index012
  · exact holo_row_code018_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code018_index000 :
    MixedNaturalRow directData (18 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 18 0 64 (0,64) 1
  · change directData.mixedMaps[18]!.pairNumbers[0]! = 64
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,64) 0 0 2 1 18
      masks000 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[0]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index001 :
    MixedNaturalRow directData (18 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 18 1 1129 (16,57) 1
  · change directData.mixedMaps[18]!.pairNumbers[1]! = 1129
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,57) 2 0 0 1 18
      masks016 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[1]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index002 :
    MixedNaturalRow directData (18 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 18 2 1197 (17,58) 1
  · change directData.mixedMaps[18]!.pairNumbers[2]! = 1197
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,58) 10 0 8 1 18
      masks017 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[2]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index003 :
    MixedNaturalRow directData (18 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 18 3 1265 (18,59) 1
  · change directData.mixedMaps[18]!.pairNumbers[3]! = 1265
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,59) 10 8 8 9 18
      masks018 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[3]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index004 :
    MixedNaturalRow directData (18 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 18 4 1333 (19,60) 1
  · change directData.mixedMaps[18]!.pairNumbers[4]! = 1333
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,60) 2 8 0 9 18
      masks019 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[4]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index005 :
    MixedNaturalRow directData (18 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 18 5 1401 (20,61) 1
  · change directData.mixedMaps[18]!.pairNumbers[5]! = 1401
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,61) 6 0 4 1 18
      masks020 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[5]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index006 :
    MixedNaturalRow directData (18 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 18 6 1469 (21,62) 1
  · change directData.mixedMaps[18]!.pairNumbers[6]! = 1469
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,62) 6 4 4 5 18
      masks021 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[6]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index007 :
    MixedNaturalRow directData (18 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 18 7 1537 (22,63) 1
  · change directData.mixedMaps[18]!.pairNumbers[7]! = 1537
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,63) 2 4 0 5 18
      masks022 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[7]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index008 :
    MixedNaturalRow directData (18 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 18 8 1607 (23,66) 1
  · change directData.mixedMaps[18]!.pairNumbers[8]! = 1607
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,66) 2 2 0 3 18
      masks023 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[8]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index009 :
    MixedNaturalRow directData (18 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 18 9 2075 (30,65) 1
  · change directData.mixedMaps[18]!.pairNumbers[9]! = 2075
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,65) 0 2 2 3 18
      masks030 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[9]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index010 :
    MixedNaturalRow directData (18 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 18 10 3835 (57,16) 1
  · change directData.mixedMaps[18]!.pairNumbers[10]! = 3835
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,16) 0 1 2 0 18
      masks057 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[10]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index011 :
    MixedNaturalRow directData (18 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 18 11 3903 (58,17) 1
  · change directData.mixedMaps[18]!.pairNumbers[11]! = 3903
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,17) 8 1 10 0 18
      masks058 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[11]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index012 :
    MixedNaturalRow directData (18 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 18 12 3971 (59,18) 1
  · change directData.mixedMaps[18]!.pairNumbers[12]! = 3971
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,18) 8 9 10 8 18
      masks059 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[12]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index013 :
    MixedNaturalRow directData (18 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 18 13 4039 (60,19) 1
  · change directData.mixedMaps[18]!.pairNumbers[13]! = 4039
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,19) 0 9 2 8 18
      masks060 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[13]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index014 :
    MixedNaturalRow directData (18 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 18 14 4107 (61,20) 1
  · change directData.mixedMaps[18]!.pairNumbers[14]! = 4107
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,20) 4 1 6 0 18
      masks061 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[14]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index015 :
    MixedNaturalRow directData (18 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 18 15 4175 (62,21) 1
  · change directData.mixedMaps[18]!.pairNumbers[15]! = 4175
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,21) 4 5 6 4 18
      masks062 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[15]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index016 :
    MixedNaturalRow directData (18 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 18 16 4243 (63,22) 1
  · change directData.mixedMaps[18]!.pairNumbers[16]! = 4243
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,22) 0 5 2 4 18
      masks063 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[16]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index017 :
    MixedNaturalRow directData (18 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 18 17 4288 (64,0) 1
  · change directData.mixedMaps[18]!.pairNumbers[17]! = 4288
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,0) 2 1 0 0 18
      masks064 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[17]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index018 :
    MixedNaturalRow directData (18 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 18 18 4385 (65,30) 1
  · change directData.mixedMaps[18]!.pairNumbers[18]! = 4385
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,30) 2 3 0 2 18
      masks065 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[18]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index019 :
    MixedNaturalRow directData (18 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 18 19 4445 (66,23) 1
  · change directData.mixedMaps[18]!.pairNumbers[19]! = 4445
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,23) 0 3 2 2 18
      masks066 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[19]! = 1
    rw [mixed_signs_code018]
    decide
  · exact Or.inl rfl

theorem mixed_row_code018_index020 :
    MixedNaturalRow directData (18 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 18 20 3193 (47,44) (-1)
  · change directData.mixedMaps[18]!.pairNumbers[20]! = 3193
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,44) 1 1 3 0 18
      masks047 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[20]! = (-1)
    rw [mixed_signs_code018]
    decide
  · exact Or.inr rfl

theorem mixed_row_code018_index021 :
    MixedNaturalRow directData (18 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 18 21 3655 (54,37) (-1)
  · change directData.mixedMaps[18]!.pairNumbers[21]! = 3655
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,37) 3 1 1 0 18
      masks054 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[21]! = (-1)
    rw [mixed_signs_code018]
    decide
  · exact Or.inr rfl

theorem mixed_row_code018_index022 :
    MixedNaturalRow directData (18 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 18 22 3731 (55,46) (-1)
  · change directData.mixedMaps[18]!.pairNumbers[22]! = 3731
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,46) 3 3 1 2 18
      masks055 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[22]! = (-1)
    rw [mixed_signs_code018]
    decide
  · exact Or.inr rfl

theorem mixed_row_code018_index023 :
    MixedNaturalRow directData (18 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 18 23 3797 (56,45) (-1)
  · change directData.mixedMaps[18]!.pairNumbers[23]! = 3797
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,45) 1 3 3 2 18
      masks056 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[23]! = (-1)
    rw [mixed_signs_code018]
    decide
  · exact Or.inr rfl

theorem mixed_row_code018_index024 :
    MixedNaturalRow directData (18 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 18 24 2533 (37,54) (-1)
  · change directData.mixedMaps[18]!.pairNumbers[24]! = 2533
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,54) 1 0 3 1 18
      masks037 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[24]! = (-1)
    rw [mixed_signs_code018]
    decide
  · exact Or.inr rfl

theorem mixed_row_code018_index025 :
    MixedNaturalRow directData (18 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 18 25 2995 (44,47) (-1)
  · change directData.mixedMaps[18]!.pairNumbers[25]! = 2995
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,47) 3 0 1 1 18
      masks044 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[25]! = (-1)
    rw [mixed_signs_code018]
    decide
  · exact Or.inr rfl

theorem mixed_row_code018_index026 :
    MixedNaturalRow directData (18 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 18 26 3071 (45,56) (-1)
  · change directData.mixedMaps[18]!.pairNumbers[26]! = 3071
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,56) 3 2 1 3 18
      masks045 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[26]! = (-1)
    rw [mixed_signs_code018]
    decide
  · exact Or.inr rfl

theorem mixed_row_code018_index027 :
    MixedNaturalRow directData (18 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 18 27 3137 (46,55) (-1)
  · change directData.mixedMaps[18]!.pairNumbers[27]! = 3137
    rw [mixed_numbers_code018]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,55) 1 2 3 3 18
      masks046 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[18]!.signs[27]! = (-1)
    rw [mixed_signs_code018]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code018 :
    ∀ i : Fin ((mixedCoordinates directData).gram 18).dimension,
      MixedRowSound directData (18 : Fin 256) i := by
  apply mixed_rows_of_natural directData 18 28 mixed_dimension_code018
  intro j
  fin_cases j
  · exact mixed_row_code018_index000
  · exact mixed_row_code018_index001
  · exact mixed_row_code018_index002
  · exact mixed_row_code018_index003
  · exact mixed_row_code018_index004
  · exact mixed_row_code018_index005
  · exact mixed_row_code018_index006
  · exact mixed_row_code018_index007
  · exact mixed_row_code018_index008
  · exact mixed_row_code018_index009
  · exact mixed_row_code018_index010
  · exact mixed_row_code018_index011
  · exact mixed_row_code018_index012
  · exact mixed_row_code018_index013
  · exact mixed_row_code018_index014
  · exact mixed_row_code018_index015
  · exact mixed_row_code018_index016
  · exact mixed_row_code018_index017
  · exact mixed_row_code018_index018
  · exact mixed_row_code018_index019
  · exact mixed_row_code018_index020
  · exact mixed_row_code018_index021
  · exact mixed_row_code018_index022
  · exact mixed_row_code018_index023
  · exact mixed_row_code018_index024
  · exact mixed_row_code018_index025
  · exact mixed_row_code018_index026
  · exact mixed_row_code018_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
