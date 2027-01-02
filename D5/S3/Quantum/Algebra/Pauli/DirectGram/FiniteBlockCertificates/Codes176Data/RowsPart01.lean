/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart01.holo_row_code177_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code177_index000 :
    HoloNaturalRow directData (177 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 177 0 251 (sortPair 3 56) 1
  · change directData.holoMaps[177]!.pairNumbers[0]! = 251
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 251 (sortPair 3 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 56) 0 8 1 3 177
      masks003 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[0]! = 1
    rw [holo_signs_code177]
    decide
  · exact Or.inl rfl

theorem holo_row_code177_index001 :
    HoloNaturalRow directData (177 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 177 1 1595 (sortPair 30 50) 1
  · change directData.holoMaps[177]!.pairNumbers[1]! = 1595
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1595 (sortPair 30 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 50) 0 2 1 9 177
      masks030 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[1]! = 1
    rw [holo_signs_code177]
    decide
  · exact Or.inl rfl

theorem holo_row_code177_index002 :
    HoloNaturalRow directData (177 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 177 2 1697 (sortPair 33 47) 1
  · change directData.holoMaps[177]!.pairNumbers[2]! = 1697
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1697 (sortPair 33 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 47) 0 10 1 1 177
      masks033 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[2]! = 1
    rw [holo_signs_code177]
    decide
  · exact Or.inl rfl

theorem holo_row_code177_index003 :
    HoloNaturalRow directData (177 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 177 3 1664 (sortPair 32 48) (-1)
  · change directData.holoMaps[177]!.pairNumbers[3]! = 1664
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1664 (sortPair 32 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 48) 8 10 9 1 177
      masks032 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[3]! = (-1)
    rw [holo_signs_code177]
    decide
  · exact Or.inr rfl

theorem holo_row_code177_index004 :
    HoloNaturalRow directData (177 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 177 4 1630 (sortPair 31 49) (-1)
  · change directData.holoMaps[177]!.pairNumbers[4]! = 1630
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1630 (sortPair 31 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 49) 8 2 9 9 177
      masks031 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[4]! = (-1)
    rw [holo_signs_code177]
    decide
  · exact Or.inr rfl

theorem holo_row_code177_index005 :
    HoloNaturalRow directData (177 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 177 5 1445 (sortPair 26 54) (-1)
  · change directData.holoMaps[177]!.pairNumbers[5]! = 1445
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1445 (sortPair 26 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 54) 2 10 3 1 177
      masks026 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[5]! = (-1)
    rw [holo_signs_code177]
    decide
  · exact Or.inr rfl

theorem holo_row_code177_index006 :
    HoloNaturalRow directData (177 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 177 6 1138 (sortPair 19 55) (-1)
  · change directData.holoMaps[177]!.pairNumbers[6]! = 1138
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1138 (sortPair 19 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 55) 2 8 3 3 177
      masks019 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[6]! = (-1)
    rw [holo_signs_code177]
    decide
  · exact Or.inr rfl

theorem holo_row_code177_index007 :
    HoloNaturalRow directData (177 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 177 7 1926 (sortPair 40 66) (-1)
  · change directData.holoMaps[177]!.pairNumbers[7]! = 1926
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1926 (sortPair 40 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 66) 1 8 0 3 177
      masks040 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[7]! = (-1)
    rw [holo_signs_code177]
    decide
  · exact Or.inr rfl

theorem holo_row_code177_index008 :
    HoloNaturalRow directData (177 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 177 8 2061 (sortPair 46 60) (-1)
  · change directData.holoMaps[177]!.pairNumbers[8]! = 2061
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 2061 (sortPair 46 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 60) 1 2 0 9 177
      masks046 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[8]! = (-1)
    rw [holo_signs_code177]
    decide
  · exact Or.inr rfl

theorem holo_rows_code177 :
    ∀ i : Fin ((holoCoordinates directData).gram 177).dimension,
      HoloRowSound directData (177 : Fin 256) i := by
  apply holo_rows_of_natural directData 177 9 holo_dimension_code177
  intro j
  fin_cases j
  · exact holo_row_code177_index000
  · exact holo_row_code177_index001
  · exact holo_row_code177_index002
  · exact holo_row_code177_index003
  · exact holo_row_code177_index004
  · exact holo_row_code177_index005
  · exact holo_row_code177_index006
  · exact holo_row_code177_index007
  · exact holo_row_code177_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code177_index000 :
    MixedNaturalRow directData (177 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 177 0 257 (3,56) 1
  · change directData.mixedMaps[177]!.pairNumbers[0]! = 257
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,56) 0 8 1 3 177
      masks003 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[0]! = 1
    rw [mixed_signs_code177]
    decide
  · exact Or.inl rfl

theorem mixed_row_code177_index001 :
    MixedNaturalRow directData (177 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 177 1 2060 (30,50) 1
  · change directData.mixedMaps[177]!.pairNumbers[1]! = 2060
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,50) 0 2 1 9 177
      masks030 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[1]! = 1
    rw [mixed_signs_code177]
    decide
  · exact Or.inl rfl

theorem mixed_row_code177_index002 :
    MixedNaturalRow directData (177 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 177 2 2258 (33,47) 1
  · change directData.mixedMaps[177]!.pairNumbers[2]! = 2258
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,47) 0 10 1 1 177
      masks033 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[2]! = 1
    rw [mixed_signs_code177]
    decide
  · exact Or.inl rfl

theorem mixed_row_code177_index003 :
    MixedNaturalRow directData (177 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 177 3 2192 (32,48) (-1)
  · change directData.mixedMaps[177]!.pairNumbers[3]! = 2192
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,48) 8 10 9 1 177
      masks032 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[3]! = (-1)
    rw [mixed_signs_code177]
    decide
  · exact Or.inr rfl

theorem mixed_row_code177_index004 :
    MixedNaturalRow directData (177 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 177 4 2126 (31,49) (-1)
  · change directData.mixedMaps[177]!.pairNumbers[4]! = 2126
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,49) 8 2 9 9 177
      masks031 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[4]! = (-1)
    rw [mixed_signs_code177]
    decide
  · exact Or.inr rfl

theorem mixed_row_code177_index005 :
    MixedNaturalRow directData (177 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 177 5 1796 (26,54) (-1)
  · change directData.mixedMaps[177]!.pairNumbers[5]! = 1796
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,54) 2 10 3 1 177
      masks026 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[5]! = (-1)
    rw [mixed_signs_code177]
    decide
  · exact Or.inr rfl

theorem mixed_row_code177_index006 :
    MixedNaturalRow directData (177 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 177 6 1328 (19,55) (-1)
  · change directData.mixedMaps[177]!.pairNumbers[6]! = 1328
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,55) 2 8 3 3 177
      masks019 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[6]! = (-1)
    rw [mixed_signs_code177]
    decide
  · exact Or.inr rfl

theorem mixed_row_code177_index007 :
    MixedNaturalRow directData (177 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 177 7 3182 (47,33) 1
  · change directData.mixedMaps[177]!.pairNumbers[7]! = 3182
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,33) 1 1 0 10 177
      masks047 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[7]! = 1
    rw [mixed_signs_code177]
    decide
  · exact Or.inl rfl

theorem mixed_row_code177_index008 :
    MixedNaturalRow directData (177 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 177 8 3380 (50,30) 1
  · change directData.mixedMaps[177]!.pairNumbers[8]! = 3380
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,30) 1 9 0 2 177
      masks050 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[8]! = 1
    rw [mixed_signs_code177]
    decide
  · exact Or.inl rfl

theorem mixed_row_code177_index009 :
    MixedNaturalRow directData (177 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 177 9 3314 (49,31) (-1)
  · change directData.mixedMaps[177]!.pairNumbers[9]! = 3314
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,31) 9 9 8 2 177
      masks049 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[9]! = (-1)
    rw [mixed_signs_code177]
    decide
  · exact Or.inr rfl

theorem mixed_row_code177_index010 :
    MixedNaturalRow directData (177 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 177 10 3248 (48,32) (-1)
  · change directData.mixedMaps[177]!.pairNumbers[10]! = 3248
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,32) 9 1 8 10 177
      masks048 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[10]! = (-1)
    rw [mixed_signs_code177]
    decide
  · exact Or.inr rfl

theorem mixed_row_code177_index011 :
    MixedNaturalRow directData (177 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 177 11 3755 (56,3) 1
  · change directData.mixedMaps[177]!.pairNumbers[11]! = 3755
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,3) 1 3 0 8 177
      masks056 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[11]! = 1
    rw [mixed_signs_code177]
    decide
  · exact Or.inl rfl

theorem mixed_row_code177_index012 :
    MixedNaturalRow directData (177 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 177 12 3704 (55,19) (-1)
  · change directData.mixedMaps[177]!.pairNumbers[12]! = 3704
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,19) 3 3 2 8 177
      masks055 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[12]! = (-1)
    rw [mixed_signs_code177]
    decide
  · exact Or.inr rfl

theorem mixed_row_code177_index013 :
    MixedNaturalRow directData (177 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 177 13 3644 (54,26) (-1)
  · change directData.mixedMaps[177]!.pairNumbers[13]! = 3644
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,26) 3 1 2 10 177
      masks054 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[13]! = (-1)
    rw [mixed_signs_code177]
    decide
  · exact Or.inr rfl

theorem mixed_row_code177_index014 :
    MixedNaturalRow directData (177 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 177 14 2746 (40,66) (-1)
  · change directData.mixedMaps[177]!.pairNumbers[14]! = 2746
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,66) 1 8 0 3 177
      masks040 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[14]! = (-1)
    rw [mixed_signs_code177]
    decide
  · exact Or.inr rfl

theorem mixed_row_code177_index015 :
    MixedNaturalRow directData (177 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 177 15 3142 (46,60) (-1)
  · change directData.mixedMaps[177]!.pairNumbers[15]! = 3142
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,60) 1 2 0 9 177
      masks046 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[15]! = (-1)
    rw [mixed_signs_code177]
    decide
  · exact Or.inr rfl

theorem mixed_row_code177_index016 :
    MixedNaturalRow directData (177 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 177 16 4066 (60,46) (-1)
  · change directData.mixedMaps[177]!.pairNumbers[16]! = 4066
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,46) 0 9 1 2 177
      masks060 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[16]! = (-1)
    rw [mixed_signs_code177]
    decide
  · exact Or.inr rfl

theorem mixed_row_code177_index017 :
    MixedNaturalRow directData (177 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 177 17 4462 (66,40) (-1)
  · change directData.mixedMaps[177]!.pairNumbers[17]! = 4462
    rw [mixed_numbers_code177]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,40) 0 3 1 8 177
      masks066 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[177]!.signs[17]! = (-1)
    rw [mixed_signs_code177]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code177 :
    ∀ i : Fin ((mixedCoordinates directData).gram 177).dimension,
      MixedRowSound directData (177 : Fin 256) i := by
  apply mixed_rows_of_natural directData 177 18 mixed_dimension_code177
  intro j
  fin_cases j
  · exact mixed_row_code177_index000
  · exact mixed_row_code177_index001
  · exact mixed_row_code177_index002
  · exact mixed_row_code177_index003
  · exact mixed_row_code177_index004
  · exact mixed_row_code177_index005
  · exact mixed_row_code177_index006
  · exact mixed_row_code177_index007
  · exact mixed_row_code177_index008
  · exact mixed_row_code177_index009
  · exact mixed_row_code177_index010
  · exact mixed_row_code177_index011
  · exact mixed_row_code177_index012
  · exact mixed_row_code177_index013
  · exact mixed_row_code177_index014
  · exact mixed_row_code177_index015
  · exact mixed_row_code177_index016
  · exact mixed_row_code177_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
