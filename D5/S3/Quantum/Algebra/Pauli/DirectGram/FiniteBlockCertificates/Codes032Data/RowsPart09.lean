/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart09
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart09.holo_row_code043_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code043_index000 :
    HoloNaturalRow directData (43 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 43 0 111 (sortPair 1 45) 1
  · change directData.holoMaps[43]!.pairNumbers[0]! = 111
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 111 (sortPair 1 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 45) 8 0 3 2 43
      masks001 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[0]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_row_code043_index001 :
    HoloNaturalRow directData (43 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 43 1 1303 (sortPair 23 38) 1
  · change directData.holoMaps[43]!.pairNumbers[1]! = 1303
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 1303 (sortPair 23 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 38) 2 2 9 0 43
      masks023 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[1]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_row_code043_index002 :
    HoloNaturalRow directData (43 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 43 2 1345 (sortPair 24 37) 1
  · change directData.holoMaps[43]!.pairNumbers[2]! = 1345
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 1345 (sortPair 24 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 37) 10 2 1 0 43
      masks024 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[2]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_row_code043_index003 :
    HoloNaturalRow directData (43 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 43 3 1390 (sortPair 25 40) 1
  · change directData.holoMaps[43]!.pairNumbers[3]! = 1390
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 1390 (sortPair 25 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 40) 10 10 1 8 43
      masks025 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[3]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_row_code043_index004 :
    HoloNaturalRow directData (43 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 43 4 1430 (sortPair 26 39) 1
  · change directData.holoMaps[43]!.pairNumbers[4]! = 1430
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 1430 (sortPair 26 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 39) 2 10 9 8 43
      masks026 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[4]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_row_code043_index005 :
    HoloNaturalRow directData (43 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 43 5 1032 (sortPair 17 46) (-1)
  · change directData.holoMaps[43]!.pairNumbers[5]! = 1032
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 1032 (sortPair 17 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 46) 10 0 1 2 43
      masks017 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[5]! = (-1)
    rw [holo_signs_code043]
    decide
  · exact Or.inr rfl

theorem holo_row_code043_index006 :
    HoloNaturalRow directData (43 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 43 6 1625 (sortPair 31 44) (-1)
  · change directData.holoMaps[43]!.pairNumbers[6]! = 1625
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 1625 (sortPair 31 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 44) 8 2 3 0 43
      masks031 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[6]! = (-1)
    rw [holo_signs_code043]
    decide
  · exact Or.inr rfl

theorem holo_row_code043_index007 :
    HoloNaturalRow directData (43 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 43 7 2105 (sortPair 48 65) 1
  · change directData.holoMaps[43]!.pairNumbers[7]! = 2105
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 2105 (sortPair 48 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 65) 9 1 2 3 43
      masks048 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[7]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_row_code043_index008 :
    HoloNaturalRow directData (43 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 43 8 2203 (sortPair 55 58) 1
  · change directData.holoMaps[43]!.pairNumbers[8]! = 2203
    rw [holo_numbers_code043]
    decide
  · exact row_decode_of_list_query directData 2203 (sortPair 55 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 58) 3 3 8 1 43
      masks055 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[43]!.signs[8]! = 1
    rw [holo_signs_code043]
    decide
  · exact Or.inl rfl

theorem holo_rows_code043 :
    ∀ i : Fin ((holoCoordinates directData).gram 43).dimension,
      HoloRowSound directData (43 : Fin 256) i := by
  apply holo_rows_of_natural directData 43 9 holo_dimension_code043
  intro j
  fin_cases j
  · exact holo_row_code043_index000
  · exact holo_row_code043_index001
  · exact holo_row_code043_index002
  · exact holo_row_code043_index003
  · exact holo_row_code043_index004
  · exact holo_row_code043_index005
  · exact holo_row_code043_index006
  · exact holo_row_code043_index007
  · exact holo_row_code043_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code043_index000 :
    MixedNaturalRow directData (43 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 43 0 112 (1,45) 1
  · change directData.mixedMaps[43]!.pairNumbers[0]! = 112
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,45) 8 0 3 2 43
      masks001 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[0]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index001 :
    MixedNaturalRow directData (43 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 43 1 1579 (23,38) 1
  · change directData.mixedMaps[43]!.pairNumbers[1]! = 1579
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,38) 2 2 9 0 43
      masks023 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[1]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index002 :
    MixedNaturalRow directData (43 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 43 2 1645 (24,37) 1
  · change directData.mixedMaps[43]!.pairNumbers[2]! = 1645
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,37) 10 2 1 0 43
      masks024 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[2]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index003 :
    MixedNaturalRow directData (43 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 43 3 1715 (25,40) 1
  · change directData.mixedMaps[43]!.pairNumbers[3]! = 1715
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,40) 10 10 1 8 43
      masks025 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[3]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index004 :
    MixedNaturalRow directData (43 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 43 4 1781 (26,39) 1
  · change directData.mixedMaps[43]!.pairNumbers[4]! = 1781
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,39) 2 10 9 8 43
      masks026 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[4]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index005 :
    MixedNaturalRow directData (43 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 43 5 1185 (17,46) (-1)
  · change directData.mixedMaps[43]!.pairNumbers[5]! = 1185
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,46) 10 0 1 2 43
      masks017 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[5]! = (-1)
    rw [mixed_signs_code043]
    decide
  · exact Or.inr rfl

theorem mixed_row_code043_index006 :
    MixedNaturalRow directData (43 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 43 6 2121 (31,44) (-1)
  · change directData.mixedMaps[43]!.pairNumbers[6]! = 2121
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,44) 8 2 3 0 43
      masks031 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[6]! = (-1)
    rw [mixed_signs_code043]
    decide
  · exact Or.inr rfl

theorem mixed_row_code043_index007 :
    MixedNaturalRow directData (43 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 43 7 2503 (37,24) 1
  · change directData.mixedMaps[43]!.pairNumbers[7]! = 2503
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,24) 1 0 10 2 43
      masks037 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[7]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index008 :
    MixedNaturalRow directData (43 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 43 8 2569 (38,23) 1
  · change directData.mixedMaps[43]!.pairNumbers[8]! = 2569
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,23) 9 0 2 2 43
      masks038 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[8]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index009 :
    MixedNaturalRow directData (43 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 43 9 2639 (39,26) 1
  · change directData.mixedMaps[43]!.pairNumbers[9]! = 2639
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,26) 9 8 2 10 43
      masks039 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[9]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index010 :
    MixedNaturalRow directData (43 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 43 10 2705 (40,25) 1
  · change directData.mixedMaps[43]!.pairNumbers[10]! = 2705
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,25) 1 8 10 10 43
      masks040 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[10]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index011 :
    MixedNaturalRow directData (43 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 43 11 3016 (45,1) 1
  · change directData.mixedMaps[43]!.pairNumbers[11]! = 3016
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,1) 3 2 8 0 43
      masks045 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[11]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index012 :
    MixedNaturalRow directData (43 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 43 12 2979 (44,31) (-1)
  · change directData.mixedMaps[43]!.pairNumbers[12]! = 2979
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,31) 3 0 8 2 43
      masks044 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[12]! = (-1)
    rw [mixed_signs_code043]
    decide
  · exact Or.inr rfl

theorem mixed_row_code043_index013 :
    MixedNaturalRow directData (43 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 43 13 3099 (46,17) (-1)
  · change directData.mixedMaps[43]!.pairNumbers[13]! = 3099
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,17) 1 2 10 0 43
      masks046 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[13]! = (-1)
    rw [mixed_signs_code043]
    decide
  · exact Or.inr rfl

theorem mixed_row_code043_index014 :
    MixedNaturalRow directData (43 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 43 14 3281 (48,65) 1
  · change directData.mixedMaps[43]!.pairNumbers[14]! = 3281
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,65) 9 1 2 3 43
      masks048 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[14]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index015 :
    MixedNaturalRow directData (43 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 43 15 3743 (55,58) 1
  · change directData.mixedMaps[43]!.pairNumbers[15]! = 3743
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,58) 3 3 8 1 43
      masks055 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[15]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index016 :
    MixedNaturalRow directData (43 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 43 16 3941 (58,55) 1
  · change directData.mixedMaps[43]!.pairNumbers[16]! = 3941
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,55) 8 1 3 3 43
      masks058 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[16]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_row_code043_index017 :
    MixedNaturalRow directData (43 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 43 17 4403 (65,48) 1
  · change directData.mixedMaps[43]!.pairNumbers[17]! = 4403
    rw [mixed_numbers_code043]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,48) 2 3 9 1 43
      masks065 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[43]!.signs[17]! = 1
    rw [mixed_signs_code043]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code043 :
    ∀ i : Fin ((mixedCoordinates directData).gram 43).dimension,
      MixedRowSound directData (43 : Fin 256) i := by
  apply mixed_rows_of_natural directData 43 18 mixed_dimension_code043
  intro j
  fin_cases j
  · exact mixed_row_code043_index000
  · exact mixed_row_code043_index001
  · exact mixed_row_code043_index002
  · exact mixed_row_code043_index003
  · exact mixed_row_code043_index004
  · exact mixed_row_code043_index005
  · exact mixed_row_code043_index006
  · exact mixed_row_code043_index007
  · exact mixed_row_code043_index008
  · exact mixed_row_code043_index009
  · exact mixed_row_code043_index010
  · exact mixed_row_code043_index011
  · exact mixed_row_code043_index012
  · exact mixed_row_code043_index013
  · exact mixed_row_code043_index014
  · exact mixed_row_code043_index015
  · exact mixed_row_code043_index016
  · exact mixed_row_code043_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
