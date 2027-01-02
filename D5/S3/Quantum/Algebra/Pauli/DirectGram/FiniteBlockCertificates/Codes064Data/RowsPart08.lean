/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart08.holo_row_code074_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code074_index000 :
    HoloNaturalRow directData (74 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 74 0 88 (sortPair 1 22) 1
  · change directData.holoMaps[74]!.pairNumbers[0]! = 88
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 88 (sortPair 1 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 22) 8 0 2 4 74
      masks001 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[0]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_row_code074_index001 :
    HoloNaturalRow directData (74 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 74 1 743 (sortPair 12 17) 1
  · change directData.holoMaps[74]!.pairNumbers[1]! = 743
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 743 (sortPair 12 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 17) 0 4 10 0 74
      masks012 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[1]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_row_code074_index002 :
    HoloNaturalRow directData (74 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 74 2 796 (sortPair 13 16) 1
  · change directData.holoMaps[74]!.pairNumbers[2]! = 796
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 796 (sortPair 13 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 16) 8 4 2 0 74
      masks013 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[2]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_row_code074_index003 :
    HoloNaturalRow directData (74 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 74 3 852 (sortPair 14 19) 1
  · change directData.holoMaps[74]!.pairNumbers[3]! = 852
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 852 (sortPair 14 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 19) 8 12 2 8 74
      masks014 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[3]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_row_code074_index004 :
    HoloNaturalRow directData (74 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 74 4 903 (sortPair 15 18) 1
  · change directData.holoMaps[74]!.pairNumbers[4]! = 903
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 903 (sortPair 15 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 18) 0 12 10 8 74
      masks015 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[4]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_row_code074_index005 :
    HoloNaturalRow directData (74 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 74 5 578 (sortPair 9 20) (-1)
  · change directData.holoMaps[74]!.pairNumbers[5]! = 578
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 578 (sortPair 9 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 20) 12 4 6 0 74
      masks009 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[5]! = (-1)
    rw [holo_signs_code074]
    decide
  · exact Or.inr rfl

theorem holo_row_code074_index006 :
    HoloNaturalRow directData (74 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 74 6 341 (sortPair 5 21) (-1)
  · change directData.holoMaps[74]!.pairNumbers[6]! = 341
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 341 (sortPair 5 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 21) 12 0 6 4 74
      masks005 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[6]! = (-1)
    rw [holo_signs_code074]
    decide
  · exact Or.inr rfl

theorem holo_row_code074_index007 :
    HoloNaturalRow directData (74 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 74 7 1344 (sortPair 24 36) 1
  · change directData.holoMaps[74]!.pairNumbers[7]! = 1344
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 1344 (sortPair 24 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 36) 10 2 0 6 74
      masks024 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[7]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_row_code074_index008 :
    HoloNaturalRow directData (74 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 74 8 1539 (sortPair 29 31) 1
  · change directData.holoMaps[74]!.pairNumbers[8]! = 1539
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 1539 (sortPair 29 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 31) 2 6 8 2 74
      masks029 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[8]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_rows_code074 :
    ∀ i : Fin ((holoCoordinates directData).gram 74).dimension,
      HoloRowSound directData (74 : Fin 256) i := by
  apply holo_rows_of_natural directData 74 9 holo_dimension_code074
  intro j
  fin_cases j
  · exact holo_row_code074_index000
  · exact holo_row_code074_index001
  · exact holo_row_code074_index002
  · exact holo_row_code074_index003
  · exact holo_row_code074_index004
  · exact holo_row_code074_index005
  · exact holo_row_code074_index006
  · exact holo_row_code074_index007
  · exact holo_row_code074_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code074_index000 :
    MixedNaturalRow directData (74 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 74 0 89 (1,22) 1
  · change directData.mixedMaps[74]!.pairNumbers[0]! = 89
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,22) 8 0 2 4 74
      masks001 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[0]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index001 :
    MixedNaturalRow directData (74 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 74 1 821 (12,17) 1
  · change directData.mixedMaps[74]!.pairNumbers[1]! = 821
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,17) 0 4 10 0 74
      masks012 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[1]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index002 :
    MixedNaturalRow directData (74 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 74 2 887 (13,16) 1
  · change directData.mixedMaps[74]!.pairNumbers[2]! = 887
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,16) 8 4 2 0 74
      masks013 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[2]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index003 :
    MixedNaturalRow directData (74 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 74 3 957 (14,19) 1
  · change directData.mixedMaps[74]!.pairNumbers[3]! = 957
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,19) 8 12 2 8 74
      masks014 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[3]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index004 :
    MixedNaturalRow directData (74 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 74 4 1023 (15,18) 1
  · change directData.mixedMaps[74]!.pairNumbers[4]! = 1023
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,18) 0 12 10 8 74
      masks015 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[4]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index005 :
    MixedNaturalRow directData (74 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 74 5 623 (9,20) (-1)
  · change directData.mixedMaps[74]!.pairNumbers[5]! = 623
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,20) 12 4 6 0 74
      masks009 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[5]! = (-1)
    rw [mixed_signs_code074]
    decide
  · exact Or.inr rfl

theorem mixed_row_code074_index006 :
    MixedNaturalRow directData (74 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 74 6 356 (5,21) (-1)
  · change directData.mixedMaps[74]!.pairNumbers[6]! = 356
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,21) 12 0 6 4 74
      masks005 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[6]! = (-1)
    rw [mixed_signs_code074]
    decide
  · exact Or.inr rfl

theorem mixed_row_code074_index007 :
    MixedNaturalRow directData (74 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 74 7 1085 (16,13) 1
  · change directData.mixedMaps[74]!.pairNumbers[7]! = 1085
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,13) 2 0 8 4 74
      masks016 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[7]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index008 :
    MixedNaturalRow directData (74 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 74 8 1151 (17,12) 1
  · change directData.mixedMaps[74]!.pairNumbers[8]! = 1151
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,12) 10 0 0 4 74
      masks017 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[8]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index009 :
    MixedNaturalRow directData (74 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 74 9 1221 (18,15) 1
  · change directData.mixedMaps[74]!.pairNumbers[9]! = 1221
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,15) 10 8 0 12 74
      masks018 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[9]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index010 :
    MixedNaturalRow directData (74 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 74 10 1287 (19,14) 1
  · change directData.mixedMaps[74]!.pairNumbers[10]! = 1287
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,14) 2 8 8 12 74
      masks019 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[10]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index011 :
    MixedNaturalRow directData (74 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 74 11 1475 (22,1) 1
  · change directData.mixedMaps[74]!.pairNumbers[11]! = 1475
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,1) 2 4 8 0 74
      masks022 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[11]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index012 :
    MixedNaturalRow directData (74 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 74 12 1412 (21,5) (-1)
  · change directData.mixedMaps[74]!.pairNumbers[12]! = 1412
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,5) 6 4 12 0 74
      masks021 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[12]! = (-1)
    rw [mixed_signs_code074]
    decide
  · exact Or.inr rfl

theorem mixed_row_code074_index013 :
    MixedNaturalRow directData (74 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 74 13 1349 (20,9) (-1)
  · change directData.mixedMaps[74]!.pairNumbers[13]! = 1349
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,9) 6 0 12 4 74
      masks020 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[13]! = (-1)
    rw [mixed_signs_code074]
    decide
  · exact Or.inr rfl

theorem mixed_row_code074_index014 :
    MixedNaturalRow directData (74 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 74 14 1644 (24,36) 1
  · change directData.mixedMaps[74]!.pairNumbers[14]! = 1644
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,36) 10 2 0 6 74
      masks024 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[14]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index015 :
    MixedNaturalRow directData (74 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 74 15 1974 (29,31) 1
  · change directData.mixedMaps[74]!.pairNumbers[15]! = 1974
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,31) 2 6 8 2 74
      masks029 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[15]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index016 :
    MixedNaturalRow directData (74 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 74 16 2106 (31,29) 1
  · change directData.mixedMaps[74]!.pairNumbers[16]! = 2106
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,29) 8 2 2 6 74
      masks031 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[16]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_row_code074_index017 :
    MixedNaturalRow directData (74 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 74 17 2436 (36,24) 1
  · change directData.mixedMaps[74]!.pairNumbers[17]! = 2436
    rw [mixed_numbers_code074]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,24) 0 6 10 2 74
      masks036 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[74]!.signs[17]! = 1
    rw [mixed_signs_code074]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code074 :
    ∀ i : Fin ((mixedCoordinates directData).gram 74).dimension,
      MixedRowSound directData (74 : Fin 256) i := by
  apply mixed_rows_of_natural directData 74 18 mixed_dimension_code074
  intro j
  fin_cases j
  · exact mixed_row_code074_index000
  · exact mixed_row_code074_index001
  · exact mixed_row_code074_index002
  · exact mixed_row_code074_index003
  · exact mixed_row_code074_index004
  · exact mixed_row_code074_index005
  · exact mixed_row_code074_index006
  · exact mixed_row_code074_index007
  · exact mixed_row_code074_index008
  · exact mixed_row_code074_index009
  · exact mixed_row_code074_index010
  · exact mixed_row_code074_index011
  · exact mixed_row_code074_index012
  · exact mixed_row_code074_index013
  · exact mixed_row_code074_index014
  · exact mixed_row_code074_index015
  · exact mixed_row_code074_index016
  · exact mixed_row_code074_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
