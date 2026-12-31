/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart04
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart04.holo_row_code196_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code196_index000 :
    HoloNaturalRow directData (196 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 196 0 11 (sortPair 0 11) 1
  · change directData.holoMaps[196]!.pairNumbers[0]! = 11
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 11 (sortPair 0 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 11) 0 0 4 12 196
      masks000 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[0]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index001 :
    HoloNaturalRow directData (196 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 196 1 203 (sortPair 3 8) 1
  · change directData.holoMaps[196]!.pairNumbers[1]! = 203
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 203 (sortPair 3 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 8) 0 8 4 4 196
      masks003 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[1]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index002 :
    HoloNaturalRow directData (196 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 196 2 1104 (sortPair 19 21) 1
  · change directData.holoMaps[196]!.pairNumbers[2]! = 1104
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 1104 (sortPair 19 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 21) 2 8 6 4 196
      masks019 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[2]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index003 :
    HoloNaturalRow directData (196 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 196 3 1419 (sortPair 26 28) 1
  · change directData.holoMaps[196]!.pairNumbers[3]! = 1419
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 1419 (sortPair 26 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 28) 2 10 6 6 196
      masks026 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[3]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index004 :
    HoloNaturalRow directData (196 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 196 4 1685 (sortPair 33 35) 1
  · change directData.holoMaps[196]!.pairNumbers[4]! = 1685
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 1685 (sortPair 33 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 35) 0 10 4 6 196
      masks033 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[4]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index005 :
    HoloNaturalRow directData (196 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 196 5 1902 (sortPair 40 42) 1
  · change directData.holoMaps[196]!.pairNumbers[5]! = 1902
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 1902 (sortPair 40 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 42) 1 8 5 4 196
      masks040 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[5]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index006 :
    HoloNaturalRow directData (196 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 196 6 2127 (sortPair 50 52) 1
  · change directData.holoMaps[196]!.pairNumbers[6]! = 2127
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 2127 (sortPair 50 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 52) 1 9 5 5 196
      masks050 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[6]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index007 :
    HoloNaturalRow directData (196 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 196 7 2252 (sortPair 60 62) 1
  · change directData.holoMaps[196]!.pairNumbers[7]! = 2252
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 2252 (sortPair 60 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 60 62) 0 9 4 5 196
      masks060 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[7]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index008 :
    HoloNaturalRow directData (196 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 196 8 140 (sortPair 2 9) (-1)
  · change directData.holoMaps[196]!.pairNumbers[8]! = 140
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 140 (sortPair 2 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 9) 8 8 12 4 196
      masks002 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[8]! = (-1)
    rw [holo_signs_code196]
    decide
  · exact Or.inr rfl

theorem holo_row_code196_index009 :
    HoloNaturalRow directData (196 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 196 9 76 (sortPair 1 10) (-1)
  · change directData.holoMaps[196]!.pairNumbers[9]! = 76
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 76 (sortPair 1 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 10) 8 0 12 12 196
      masks001 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[9]! = (-1)
    rw [holo_signs_code196]
    decide
  · exact Or.inr rfl

theorem holo_row_code196_index010 :
    HoloNaturalRow directData (196 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 196 10 273 (sortPair 4 15) (-1)
  · change directData.holoMaps[196]!.pairNumbers[10]! = 273
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 273 (sortPair 4 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 15) 4 0 0 12 196
      masks004 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[10]! = (-1)
    rw [holo_signs_code196]
    decide
  · exact Or.inr rfl

theorem holo_row_code196_index011 :
    HoloNaturalRow directData (196 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 196 11 453 (sortPair 7 12) (-1)
  · change directData.holoMaps[196]!.pairNumbers[11]! = 453
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 453 (sortPair 7 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 12) 4 8 0 4 196
      masks007 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[11]! = (-1)
    rw [holo_signs_code196]
    decide
  · exact Or.inr rfl

theorem holo_row_code196_index012 :
    HoloNaturalRow directData (196 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 196 12 394 (sortPair 6 13) 1
  · change directData.holoMaps[196]!.pairNumbers[12]! = 394
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 394 (sortPair 6 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 13) 12 8 8 4 196
      masks006 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[12]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_row_code196_index013 :
    HoloNaturalRow directData (196 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 196 13 334 (sortPair 5 14) 1
  · change directData.holoMaps[196]!.pairNumbers[13]! = 334
    rw [holo_numbers_code196]
    decide
  · exact row_decode_of_list_query directData 334 (sortPair 5 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 14) 12 0 8 12 196
      masks005 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[196]!.signs[13]! = 1
    rw [holo_signs_code196]
    decide
  · exact Or.inl rfl

theorem holo_rows_code196 :
    ∀ i : Fin ((holoCoordinates directData).gram 196).dimension,
      HoloRowSound directData (196 : Fin 256) i := by
  apply holo_rows_of_natural directData 196 14 holo_dimension_code196
  intro j
  fin_cases j
  · exact holo_row_code196_index000
  · exact holo_row_code196_index001
  · exact holo_row_code196_index002
  · exact holo_row_code196_index003
  · exact holo_row_code196_index004
  · exact holo_row_code196_index005
  · exact holo_row_code196_index006
  · exact holo_row_code196_index007
  · exact holo_row_code196_index008
  · exact holo_row_code196_index009
  · exact holo_row_code196_index010
  · exact holo_row_code196_index011
  · exact holo_row_code196_index012
  · exact holo_row_code196_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code196_index000 :
    MixedNaturalRow directData (196 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 196 0 11 (0,11) 1
  · change directData.mixedMaps[196]!.pairNumbers[0]! = 11
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,11) 0 0 4 12 196
      masks000 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[0]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index001 :
    MixedNaturalRow directData (196 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 196 1 209 (3,8) 1
  · change directData.mixedMaps[196]!.pairNumbers[1]! = 209
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,8) 0 8 4 4 196
      masks003 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[1]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index002 :
    MixedNaturalRow directData (196 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 196 2 1294 (19,21) 1
  · change directData.mixedMaps[196]!.pairNumbers[2]! = 1294
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,21) 2 8 6 4 196
      masks019 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[2]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index003 :
    MixedNaturalRow directData (196 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 196 3 1770 (26,28) 1
  · change directData.mixedMaps[196]!.pairNumbers[3]! = 1770
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,28) 2 10 6 6 196
      masks026 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[3]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index004 :
    MixedNaturalRow directData (196 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 196 4 2246 (33,35) 1
  · change directData.mixedMaps[196]!.pairNumbers[4]! = 2246
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,35) 0 10 4 6 196
      masks033 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[4]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index005 :
    MixedNaturalRow directData (196 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 196 5 2722 (40,42) 1
  · change directData.mixedMaps[196]!.pairNumbers[5]! = 2722
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,42) 1 8 5 4 196
      masks040 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[5]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index006 :
    MixedNaturalRow directData (196 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 196 6 3402 (50,52) 1
  · change directData.mixedMaps[196]!.pairNumbers[6]! = 3402
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,52) 1 9 5 5 196
      masks050 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[6]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index007 :
    MixedNaturalRow directData (196 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 196 7 4082 (60,62) 1
  · change directData.mixedMaps[196]!.pairNumbers[7]! = 4082
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,62) 0 9 4 5 196
      masks060 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[7]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index008 :
    MixedNaturalRow directData (196 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 196 8 143 (2,9) (-1)
  · change directData.mixedMaps[196]!.pairNumbers[8]! = 143
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,9) 8 8 12 4 196
      masks002 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[8]! = (-1)
    rw [mixed_signs_code196]
    decide
  · exact Or.inr rfl

theorem mixed_row_code196_index009 :
    MixedNaturalRow directData (196 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 196 9 77 (1,10) (-1)
  · change directData.mixedMaps[196]!.pairNumbers[9]! = 77
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,10) 8 0 12 12 196
      masks001 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[9]! = (-1)
    rw [mixed_signs_code196]
    decide
  · exact Or.inr rfl

theorem mixed_row_code196_index010 :
    MixedNaturalRow directData (196 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 196 10 539 (8,3) 1
  · change directData.mixedMaps[196]!.pairNumbers[10]! = 539
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,3) 4 4 0 8 196
      masks008 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[10]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index011 :
    MixedNaturalRow directData (196 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 196 11 1426 (21,19) 1
  · change directData.mixedMaps[196]!.pairNumbers[11]! = 1426
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,19) 6 4 2 8 196
      masks021 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[11]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index012 :
    MixedNaturalRow directData (196 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 196 12 1902 (28,26) 1
  · change directData.mixedMaps[196]!.pairNumbers[12]! = 1902
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,26) 6 6 2 10 196
      masks028 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[12]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index013 :
    MixedNaturalRow directData (196 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 196 13 2378 (35,33) 1
  · change directData.mixedMaps[196]!.pairNumbers[13]! = 2378
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,33) 4 6 0 10 196
      masks035 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[13]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index014 :
    MixedNaturalRow directData (196 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 196 14 2854 (42,40) 1
  · change directData.mixedMaps[196]!.pairNumbers[14]! = 2854
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,40) 5 4 1 8 196
      masks042 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[14]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index015 :
    MixedNaturalRow directData (196 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 196 15 3534 (52,50) 1
  · change directData.mixedMaps[196]!.pairNumbers[15]! = 3534
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,50) 5 5 1 9 196
      masks052 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[15]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index016 :
    MixedNaturalRow directData (196 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 196 16 4214 (62,60) 1
  · change directData.mixedMaps[196]!.pairNumbers[16]! = 4214
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,60) 4 5 0 9 196
      masks062 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[16]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index017 :
    MixedNaturalRow directData (196 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 196 17 737 (11,0) 1
  · change directData.mixedMaps[196]!.pairNumbers[17]! = 737
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,0) 4 12 0 0 196
      masks011 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[17]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index018 :
    MixedNaturalRow directData (196 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 196 18 671 (10,1) (-1)
  · change directData.mixedMaps[196]!.pairNumbers[18]! = 671
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,1) 12 12 8 0 196
      masks010 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[18]! = (-1)
    rw [mixed_signs_code196]
    decide
  · exact Or.inr rfl

theorem mixed_row_code196_index019 :
    MixedNaturalRow directData (196 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 196 19 605 (9,2) (-1)
  · change directData.mixedMaps[196]!.pairNumbers[19]! = 605
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,2) 12 4 8 8 196
      masks009 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[19]! = (-1)
    rw [mixed_signs_code196]
    decide
  · exact Or.inr rfl

theorem mixed_row_code196_index020 :
    MixedNaturalRow directData (196 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 196 20 283 (4,15) (-1)
  · change directData.mixedMaps[196]!.pairNumbers[20]! = 283
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,15) 4 0 0 12 196
      masks004 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[20]! = (-1)
    rw [mixed_signs_code196]
    decide
  · exact Or.inr rfl

theorem mixed_row_code196_index021 :
    MixedNaturalRow directData (196 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 196 21 481 (7,12) (-1)
  · change directData.mixedMaps[196]!.pairNumbers[21]! = 481
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,12) 4 8 0 4 196
      masks007 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[21]! = (-1)
    rw [mixed_signs_code196]
    decide
  · exact Or.inr rfl

theorem mixed_row_code196_index022 :
    MixedNaturalRow directData (196 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 196 22 415 (6,13) 1
  · change directData.mixedMaps[196]!.pairNumbers[22]! = 415
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,13) 12 8 8 4 196
      masks006 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[22]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index023 :
    MixedNaturalRow directData (196 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 196 23 349 (5,14) 1
  · change directData.mixedMaps[196]!.pairNumbers[23]! = 349
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,14) 12 0 8 12 196
      masks005 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[23]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index024 :
    MixedNaturalRow directData (196 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 196 24 811 (12,7) (-1)
  · change directData.mixedMaps[196]!.pairNumbers[24]! = 811
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,7) 0 4 4 8 196
      masks012 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[24]! = (-1)
    rw [mixed_signs_code196]
    decide
  · exact Or.inr rfl

theorem mixed_row_code196_index025 :
    MixedNaturalRow directData (196 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 196 25 1009 (15,4) (-1)
  · change directData.mixedMaps[196]!.pairNumbers[25]! = 1009
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,4) 0 12 4 0 196
      masks015 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[25]! = (-1)
    rw [mixed_signs_code196]
    decide
  · exact Or.inr rfl

theorem mixed_row_code196_index026 :
    MixedNaturalRow directData (196 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 196 26 943 (14,5) 1
  · change directData.mixedMaps[196]!.pairNumbers[26]! = 943
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,5) 8 12 12 0 196
      masks014 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[26]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_row_code196_index027 :
    MixedNaturalRow directData (196 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 196 27 877 (13,6) 1
  · change directData.mixedMaps[196]!.pairNumbers[27]! = 877
    rw [mixed_numbers_code196]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,6) 8 4 12 8 196
      masks013 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[196]!.signs[27]! = 1
    rw [mixed_signs_code196]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code196 :
    ∀ i : Fin ((mixedCoordinates directData).gram 196).dimension,
      MixedRowSound directData (196 : Fin 256) i := by
  apply mixed_rows_of_natural directData 196 28 mixed_dimension_code196
  intro j
  fin_cases j
  · exact mixed_row_code196_index000
  · exact mixed_row_code196_index001
  · exact mixed_row_code196_index002
  · exact mixed_row_code196_index003
  · exact mixed_row_code196_index004
  · exact mixed_row_code196_index005
  · exact mixed_row_code196_index006
  · exact mixed_row_code196_index007
  · exact mixed_row_code196_index008
  · exact mixed_row_code196_index009
  · exact mixed_row_code196_index010
  · exact mixed_row_code196_index011
  · exact mixed_row_code196_index012
  · exact mixed_row_code196_index013
  · exact mixed_row_code196_index014
  · exact mixed_row_code196_index015
  · exact mixed_row_code196_index016
  · exact mixed_row_code196_index017
  · exact mixed_row_code196_index018
  · exact mixed_row_code196_index019
  · exact mixed_row_code196_index020
  · exact mixed_row_code196_index021
  · exact mixed_row_code196_index022
  · exact mixed_row_code196_index023
  · exact mixed_row_code196_index024
  · exact mixed_row_code196_index025
  · exact mixed_row_code196_index026
  · exact mixed_row_code196_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
