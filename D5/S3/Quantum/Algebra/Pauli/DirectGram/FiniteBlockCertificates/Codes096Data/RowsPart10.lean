/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart10
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart10.holo_row_code106_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code106_index000 :
    HoloNaturalRow directData (106 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 106 0 95 (sortPair 1 29) 1
  · change directData.holoMaps[106]!.pairNumbers[0]! = 95
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 95 (sortPair 1 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 29) 8 0 2 6 106
      masks001 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[0]! = 1
    rw [holo_signs_code106]
    decide
  · exact Or.inl rfl

theorem holo_row_code106_index001 :
    HoloNaturalRow directData (106 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 106 1 750 (sortPair 12 24) 1
  · change directData.holoMaps[106]!.pairNumbers[1]! = 750
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 750 (sortPair 12 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 24) 0 4 10 2 106
      masks012 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[1]! = 1
    rw [holo_signs_code106]
    decide
  · exact Or.inl rfl

theorem holo_row_code106_index002 :
    HoloNaturalRow directData (106 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 106 2 803 (sortPair 13 23) 1
  · change directData.holoMaps[106]!.pairNumbers[2]! = 803
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 803 (sortPair 13 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 23) 8 4 2 2 106
      masks013 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[2]! = 1
    rw [holo_signs_code106]
    decide
  · exact Or.inl rfl

theorem holo_row_code106_index003 :
    HoloNaturalRow directData (106 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 106 3 859 (sortPair 14 26) 1
  · change directData.holoMaps[106]!.pairNumbers[3]! = 859
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 859 (sortPair 14 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 26) 8 12 2 10 106
      masks014 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[3]! = 1
    rw [holo_signs_code106]
    decide
  · exact Or.inl rfl

theorem holo_row_code106_index004 :
    HoloNaturalRow directData (106 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 106 4 910 (sortPair 15 25) 1
  · change directData.holoMaps[106]!.pairNumbers[4]! = 910
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 910 (sortPair 15 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 25) 0 12 10 10 106
      masks015 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[4]! = 1
    rw [holo_signs_code106]
    decide
  · exact Or.inl rfl

theorem holo_row_code106_index005 :
    HoloNaturalRow directData (106 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 106 5 585 (sortPair 9 27) (-1)
  · change directData.holoMaps[106]!.pairNumbers[5]! = 585
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 585 (sortPair 9 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 27) 12 4 6 2 106
      masks009 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[5]! = (-1)
    rw [holo_signs_code106]
    decide
  · exact Or.inr rfl

theorem holo_row_code106_index006 :
    HoloNaturalRow directData (106 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 106 6 348 (sortPair 5 28) (-1)
  · change directData.holoMaps[106]!.pairNumbers[6]! = 348
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 348 (sortPair 5 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 28) 12 0 6 6 106
      masks005 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[6]! = (-1)
    rw [holo_signs_code106]
    decide
  · exact Or.inr rfl

theorem holo_row_code106_index007 :
    HoloNaturalRow directData (106 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 106 7 1022 (sortPair 17 36) (-1)
  · change directData.holoMaps[106]!.pairNumbers[7]! = 1022
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 1022 (sortPair 17 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 36) 10 0 0 6 106
      masks017 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[7]! = (-1)
    rw [holo_signs_code106]
    decide
  · exact Or.inr rfl

theorem holo_row_code106_index008 :
    HoloNaturalRow directData (106 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 106 8 1252 (sortPair 22 31) (-1)
  · change directData.holoMaps[106]!.pairNumbers[8]! = 1252
    rw [holo_numbers_code106]
    decide
  · exact row_decode_of_list_query directData 1252 (sortPair 22 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 31) 2 4 8 2 106
      masks022 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[106]!.signs[8]! = (-1)
    rw [holo_signs_code106]
    decide
  · exact Or.inr rfl

theorem holo_rows_code106 :
    ∀ i : Fin ((holoCoordinates directData).gram 106).dimension,
      HoloRowSound directData (106 : Fin 256) i := by
  apply holo_rows_of_natural directData 106 9 holo_dimension_code106
  intro j
  fin_cases j
  · exact holo_row_code106_index000
  · exact holo_row_code106_index001
  · exact holo_row_code106_index002
  · exact holo_row_code106_index003
  · exact holo_row_code106_index004
  · exact holo_row_code106_index005
  · exact holo_row_code106_index006
  · exact holo_row_code106_index007
  · exact holo_row_code106_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code106_index000 :
    MixedNaturalRow directData (106 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 106 0 96 (1,29) 1
  · change directData.mixedMaps[106]!.pairNumbers[0]! = 96
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,29) 8 0 2 6 106
      masks001 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[0]! = 1
    rw [mixed_signs_code106]
    decide
  · exact Or.inl rfl

theorem mixed_row_code106_index001 :
    MixedNaturalRow directData (106 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 106 1 828 (12,24) 1
  · change directData.mixedMaps[106]!.pairNumbers[1]! = 828
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,24) 0 4 10 2 106
      masks012 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[1]! = 1
    rw [mixed_signs_code106]
    decide
  · exact Or.inl rfl

theorem mixed_row_code106_index002 :
    MixedNaturalRow directData (106 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 106 2 894 (13,23) 1
  · change directData.mixedMaps[106]!.pairNumbers[2]! = 894
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,23) 8 4 2 2 106
      masks013 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[2]! = 1
    rw [mixed_signs_code106]
    decide
  · exact Or.inl rfl

theorem mixed_row_code106_index003 :
    MixedNaturalRow directData (106 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 106 3 964 (14,26) 1
  · change directData.mixedMaps[106]!.pairNumbers[3]! = 964
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,26) 8 12 2 10 106
      masks014 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[3]! = 1
    rw [mixed_signs_code106]
    decide
  · exact Or.inl rfl

theorem mixed_row_code106_index004 :
    MixedNaturalRow directData (106 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 106 4 1030 (15,25) 1
  · change directData.mixedMaps[106]!.pairNumbers[4]! = 1030
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,25) 0 12 10 10 106
      masks015 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[4]! = 1
    rw [mixed_signs_code106]
    decide
  · exact Or.inl rfl

theorem mixed_row_code106_index005 :
    MixedNaturalRow directData (106 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 106 5 630 (9,27) (-1)
  · change directData.mixedMaps[106]!.pairNumbers[5]! = 630
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,27) 12 4 6 2 106
      masks009 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[5]! = (-1)
    rw [mixed_signs_code106]
    decide
  · exact Or.inr rfl

theorem mixed_row_code106_index006 :
    MixedNaturalRow directData (106 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 106 6 363 (5,28) (-1)
  · change directData.mixedMaps[106]!.pairNumbers[6]! = 363
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,28) 12 0 6 6 106
      masks005 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[6]! = (-1)
    rw [mixed_signs_code106]
    decide
  · exact Or.inr rfl

theorem mixed_row_code106_index007 :
    MixedNaturalRow directData (106 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 106 7 1554 (23,13) 1
  · change directData.mixedMaps[106]!.pairNumbers[7]! = 1554
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,13) 2 2 8 4 106
      masks023 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[7]! = 1
    rw [mixed_signs_code106]
    decide
  · exact Or.inl rfl

theorem mixed_row_code106_index008 :
    MixedNaturalRow directData (106 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 106 8 1620 (24,12) 1
  · change directData.mixedMaps[106]!.pairNumbers[8]! = 1620
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,12) 10 2 0 4 106
      masks024 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[8]! = 1
    rw [mixed_signs_code106]
    decide
  · exact Or.inl rfl

theorem mixed_row_code106_index009 :
    MixedNaturalRow directData (106 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 106 9 1690 (25,15) 1
  · change directData.mixedMaps[106]!.pairNumbers[9]! = 1690
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,15) 10 10 0 12 106
      masks025 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[9]! = 1
    rw [mixed_signs_code106]
    decide
  · exact Or.inl rfl

theorem mixed_row_code106_index010 :
    MixedNaturalRow directData (106 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 106 10 1756 (26,14) 1
  · change directData.mixedMaps[106]!.pairNumbers[10]! = 1756
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,14) 2 10 8 12 106
      masks026 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[10]! = 1
    rw [mixed_signs_code106]
    decide
  · exact Or.inl rfl

theorem mixed_row_code106_index011 :
    MixedNaturalRow directData (106 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 106 11 1944 (29,1) 1
  · change directData.mixedMaps[106]!.pairNumbers[11]! = 1944
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,1) 2 6 8 0 106
      masks029 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[11]! = 1
    rw [mixed_signs_code106]
    decide
  · exact Or.inl rfl

theorem mixed_row_code106_index012 :
    MixedNaturalRow directData (106 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 106 12 1881 (28,5) (-1)
  · change directData.mixedMaps[106]!.pairNumbers[12]! = 1881
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,5) 6 6 12 0 106
      masks028 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[12]! = (-1)
    rw [mixed_signs_code106]
    decide
  · exact Or.inr rfl

theorem mixed_row_code106_index013 :
    MixedNaturalRow directData (106 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 106 13 1818 (27,9) (-1)
  · change directData.mixedMaps[106]!.pairNumbers[13]! = 1818
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,9) 6 2 12 4 106
      masks027 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[13]! = (-1)
    rw [mixed_signs_code106]
    decide
  · exact Or.inr rfl

theorem mixed_row_code106_index014 :
    MixedNaturalRow directData (106 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 106 14 1175 (17,36) (-1)
  · change directData.mixedMaps[106]!.pairNumbers[14]! = 1175
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,36) 10 0 0 6 106
      masks017 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[14]! = (-1)
    rw [mixed_signs_code106]
    decide
  · exact Or.inr rfl

theorem mixed_row_code106_index015 :
    MixedNaturalRow directData (106 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 106 15 1505 (22,31) (-1)
  · change directData.mixedMaps[106]!.pairNumbers[15]! = 1505
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,31) 2 4 8 2 106
      masks022 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[15]! = (-1)
    rw [mixed_signs_code106]
    decide
  · exact Or.inr rfl

theorem mixed_row_code106_index016 :
    MixedNaturalRow directData (106 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 106 16 2099 (31,22) (-1)
  · change directData.mixedMaps[106]!.pairNumbers[16]! = 2099
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,22) 8 2 2 4 106
      masks031 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[16]! = (-1)
    rw [mixed_signs_code106]
    decide
  · exact Or.inr rfl

theorem mixed_row_code106_index017 :
    MixedNaturalRow directData (106 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 106 17 2429 (36,17) (-1)
  · change directData.mixedMaps[106]!.pairNumbers[17]! = 2429
    rw [mixed_numbers_code106]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,17) 0 6 10 0 106
      masks036 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[106]!.signs[17]! = (-1)
    rw [mixed_signs_code106]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code106 :
    ∀ i : Fin ((mixedCoordinates directData).gram 106).dimension,
      MixedRowSound directData (106 : Fin 256) i := by
  apply mixed_rows_of_natural directData 106 18 mixed_dimension_code106
  intro j
  fin_cases j
  · exact mixed_row_code106_index000
  · exact mixed_row_code106_index001
  · exact mixed_row_code106_index002
  · exact mixed_row_code106_index003
  · exact mixed_row_code106_index004
  · exact mixed_row_code106_index005
  · exact mixed_row_code106_index006
  · exact mixed_row_code106_index007
  · exact mixed_row_code106_index008
  · exact mixed_row_code106_index009
  · exact mixed_row_code106_index010
  · exact mixed_row_code106_index011
  · exact mixed_row_code106_index012
  · exact mixed_row_code106_index013
  · exact mixed_row_code106_index014
  · exact mixed_row_code106_index015
  · exact mixed_row_code106_index016
  · exact mixed_row_code106_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
