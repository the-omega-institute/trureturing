/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart14
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart14.holo_row_code110_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code110_index000 :
    HoloNaturalRow directData (110 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 110 0 94 (sortPair 1 28) 1
  · change directData.holoMaps[110]!.pairNumbers[0]! = 94
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 94 (sortPair 1 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 28) 8 0 6 6 110
      masks001 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[0]! = 1
    rw [holo_signs_code110]
    decide
  · exact Or.inl rfl

theorem holo_row_code110_index001 :
    HoloNaturalRow directData (110 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 110 1 524 (sortPair 8 24) 1
  · change directData.holoMaps[110]!.pairNumbers[1]! = 524
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 524 (sortPair 8 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 24) 4 4 10 2 110
      masks008 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[1]! = 1
    rw [holo_signs_code110]
    decide
  · exact Or.inl rfl

theorem holo_row_code110_index002 :
    HoloNaturalRow directData (110 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 110 2 581 (sortPair 9 23) 1
  · change directData.holoMaps[110]!.pairNumbers[2]! = 581
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 581 (sortPair 9 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 23) 12 4 2 2 110
      masks009 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[2]! = 1
    rw [holo_signs_code110]
    decide
  · exact Or.inl rfl

theorem holo_row_code110_index003 :
    HoloNaturalRow directData (110 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 110 3 641 (sortPair 10 26) 1
  · change directData.holoMaps[110]!.pairNumbers[3]! = 641
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 641 (sortPair 10 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 26) 12 12 2 10 110
      masks010 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[3]! = 1
    rw [holo_signs_code110]
    decide
  · exact Or.inl rfl

theorem holo_row_code110_index004 :
    HoloNaturalRow directData (110 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 110 4 696 (sortPair 11 25) 1
  · change directData.holoMaps[110]!.pairNumbers[4]! = 696
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 696 (sortPair 11 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 25) 4 12 10 10 110
      masks011 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[4]! = 1
    rw [holo_signs_code110]
    decide
  · exact Or.inl rfl

theorem holo_row_code110_index005 :
    HoloNaturalRow directData (110 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 110 5 349 (sortPair 5 29) (-1)
  · change directData.holoMaps[110]!.pairNumbers[5]! = 349
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 349 (sortPair 5 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 29) 12 0 2 6 110
      masks005 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[5]! = (-1)
    rw [holo_signs_code110]
    decide
  · exact Or.inr rfl

theorem holo_row_code110_index006 :
    HoloNaturalRow directData (110 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 110 6 807 (sortPair 13 27) (-1)
  · change directData.holoMaps[110]!.pairNumbers[6]! = 807
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 807 (sortPair 13 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 27) 8 4 6 2 110
      masks013 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[6]! = (-1)
    rw [holo_signs_code110]
    decide
  · exact Or.inr rfl

theorem holo_row_code110_index007 :
    HoloNaturalRow directData (110 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 110 7 1021 (sortPair 17 35) (-1)
  · change directData.holoMaps[110]!.pairNumbers[7]! = 1021
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 1021 (sortPair 17 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 35) 10 0 4 6 110
      masks017 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[7]! = (-1)
    rw [holo_signs_code110]
    decide
  · exact Or.inr rfl

theorem holo_row_code110_index008 :
    HoloNaturalRow directData (110 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 110 8 1207 (sortPair 21 31) (-1)
  · change directData.holoMaps[110]!.pairNumbers[8]! = 1207
    rw [holo_numbers_code110]
    decide
  · exact row_decode_of_list_query directData 1207 (sortPair 21 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 31) 6 4 8 2 110
      masks021 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[110]!.signs[8]! = (-1)
    rw [holo_signs_code110]
    decide
  · exact Or.inr rfl

theorem holo_rows_code110 :
    ∀ i : Fin ((holoCoordinates directData).gram 110).dimension,
      HoloRowSound directData (110 : Fin 256) i := by
  apply holo_rows_of_natural directData 110 9 holo_dimension_code110
  intro j
  fin_cases j
  · exact holo_row_code110_index000
  · exact holo_row_code110_index001
  · exact holo_row_code110_index002
  · exact holo_row_code110_index003
  · exact holo_row_code110_index004
  · exact holo_row_code110_index005
  · exact holo_row_code110_index006
  · exact holo_row_code110_index007
  · exact holo_row_code110_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code110_index000 :
    MixedNaturalRow directData (110 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 110 0 95 (1,28) 1
  · change directData.mixedMaps[110]!.pairNumbers[0]! = 95
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,28) 8 0 6 6 110
      masks001 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[0]! = 1
    rw [mixed_signs_code110]
    decide
  · exact Or.inl rfl

theorem mixed_row_code110_index001 :
    MixedNaturalRow directData (110 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 110 1 560 (8,24) 1
  · change directData.mixedMaps[110]!.pairNumbers[1]! = 560
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,24) 4 4 10 2 110
      masks008 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[1]! = 1
    rw [mixed_signs_code110]
    decide
  · exact Or.inl rfl

theorem mixed_row_code110_index002 :
    MixedNaturalRow directData (110 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 110 2 626 (9,23) 1
  · change directData.mixedMaps[110]!.pairNumbers[2]! = 626
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,23) 12 4 2 2 110
      masks009 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[2]! = 1
    rw [mixed_signs_code110]
    decide
  · exact Or.inl rfl

theorem mixed_row_code110_index003 :
    MixedNaturalRow directData (110 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 110 3 696 (10,26) 1
  · change directData.mixedMaps[110]!.pairNumbers[3]! = 696
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,26) 12 12 2 10 110
      masks010 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[3]! = 1
    rw [mixed_signs_code110]
    decide
  · exact Or.inl rfl

theorem mixed_row_code110_index004 :
    MixedNaturalRow directData (110 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 110 4 762 (11,25) 1
  · change directData.mixedMaps[110]!.pairNumbers[4]! = 762
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,25) 4 12 10 10 110
      masks011 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[4]! = 1
    rw [mixed_signs_code110]
    decide
  · exact Or.inl rfl

theorem mixed_row_code110_index005 :
    MixedNaturalRow directData (110 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 110 5 364 (5,29) (-1)
  · change directData.mixedMaps[110]!.pairNumbers[5]! = 364
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,29) 12 0 2 6 110
      masks005 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[5]! = (-1)
    rw [mixed_signs_code110]
    decide
  · exact Or.inr rfl

theorem mixed_row_code110_index006 :
    MixedNaturalRow directData (110 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 110 6 898 (13,27) (-1)
  · change directData.mixedMaps[110]!.pairNumbers[6]! = 898
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,27) 8 4 6 2 110
      masks013 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[6]! = (-1)
    rw [mixed_signs_code110]
    decide
  · exact Or.inr rfl

theorem mixed_row_code110_index007 :
    MixedNaturalRow directData (110 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 110 7 1550 (23,9) 1
  · change directData.mixedMaps[110]!.pairNumbers[7]! = 1550
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,9) 2 2 12 4 110
      masks023 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[7]! = 1
    rw [mixed_signs_code110]
    decide
  · exact Or.inl rfl

theorem mixed_row_code110_index008 :
    MixedNaturalRow directData (110 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 110 8 1616 (24,8) 1
  · change directData.mixedMaps[110]!.pairNumbers[8]! = 1616
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,8) 10 2 4 4 110
      masks024 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[8]! = 1
    rw [mixed_signs_code110]
    decide
  · exact Or.inl rfl

theorem mixed_row_code110_index009 :
    MixedNaturalRow directData (110 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 110 9 1686 (25,11) 1
  · change directData.mixedMaps[110]!.pairNumbers[9]! = 1686
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,11) 10 10 4 12 110
      masks025 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[9]! = 1
    rw [mixed_signs_code110]
    decide
  · exact Or.inl rfl

theorem mixed_row_code110_index010 :
    MixedNaturalRow directData (110 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 110 10 1752 (26,10) 1
  · change directData.mixedMaps[110]!.pairNumbers[10]! = 1752
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,10) 2 10 12 12 110
      masks026 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[10]! = 1
    rw [mixed_signs_code110]
    decide
  · exact Or.inl rfl

theorem mixed_row_code110_index011 :
    MixedNaturalRow directData (110 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 110 11 1877 (28,1) 1
  · change directData.mixedMaps[110]!.pairNumbers[11]! = 1877
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,1) 6 6 8 0 110
      masks028 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[11]! = 1
    rw [mixed_signs_code110]
    decide
  · exact Or.inl rfl

theorem mixed_row_code110_index012 :
    MixedNaturalRow directData (110 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 110 12 1822 (27,13) (-1)
  · change directData.mixedMaps[110]!.pairNumbers[12]! = 1822
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,13) 6 2 8 4 110
      masks027 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[12]! = (-1)
    rw [mixed_signs_code110]
    decide
  · exact Or.inr rfl

theorem mixed_row_code110_index013 :
    MixedNaturalRow directData (110 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 110 13 1948 (29,5) (-1)
  · change directData.mixedMaps[110]!.pairNumbers[13]! = 1948
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,5) 2 6 12 0 110
      masks029 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[13]! = (-1)
    rw [mixed_signs_code110]
    decide
  · exact Or.inr rfl

theorem mixed_row_code110_index014 :
    MixedNaturalRow directData (110 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 110 14 1174 (17,35) (-1)
  · change directData.mixedMaps[110]!.pairNumbers[14]! = 1174
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,35) 10 0 4 6 110
      masks017 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[14]! = (-1)
    rw [mixed_signs_code110]
    decide
  · exact Or.inr rfl

theorem mixed_row_code110_index015 :
    MixedNaturalRow directData (110 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 110 15 1438 (21,31) (-1)
  · change directData.mixedMaps[110]!.pairNumbers[15]! = 1438
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,31) 6 4 8 2 110
      masks021 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[15]! = (-1)
    rw [mixed_signs_code110]
    decide
  · exact Or.inr rfl

theorem mixed_row_code110_index016 :
    MixedNaturalRow directData (110 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 110 16 2098 (31,21) (-1)
  · change directData.mixedMaps[110]!.pairNumbers[16]! = 2098
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,21) 8 2 6 4 110
      masks031 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[16]! = (-1)
    rw [mixed_signs_code110]
    decide
  · exact Or.inr rfl

theorem mixed_row_code110_index017 :
    MixedNaturalRow directData (110 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 110 17 2362 (35,17) (-1)
  · change directData.mixedMaps[110]!.pairNumbers[17]! = 2362
    rw [mixed_numbers_code110]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,17) 4 6 10 0 110
      masks035 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[110]!.signs[17]! = (-1)
    rw [mixed_signs_code110]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code110 :
    ∀ i : Fin ((mixedCoordinates directData).gram 110).dimension,
      MixedRowSound directData (110 : Fin 256) i := by
  apply mixed_rows_of_natural directData 110 18 mixed_dimension_code110
  intro j
  fin_cases j
  · exact mixed_row_code110_index000
  · exact mixed_row_code110_index001
  · exact mixed_row_code110_index002
  · exact mixed_row_code110_index003
  · exact mixed_row_code110_index004
  · exact mixed_row_code110_index005
  · exact mixed_row_code110_index006
  · exact mixed_row_code110_index007
  · exact mixed_row_code110_index008
  · exact mixed_row_code110_index009
  · exact mixed_row_code110_index010
  · exact mixed_row_code110_index011
  · exact mixed_row_code110_index012
  · exact mixed_row_code110_index013
  · exact mixed_row_code110_index014
  · exact mixed_row_code110_index015
  · exact mixed_row_code110_index016
  · exact mixed_row_code110_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
