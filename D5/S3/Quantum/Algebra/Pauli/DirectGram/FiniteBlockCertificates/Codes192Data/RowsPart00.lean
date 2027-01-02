/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart00.holo_row_code192_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code192_index000 :
    HoloNaturalRow directData (192 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 192 0 15 (sortPair 0 15) 1
  · change directData.holoMaps[192]!.pairNumbers[0]! = 15
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 15 (sortPair 0 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 15) 0 0 0 12 192
      masks000 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[0]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index001 :
    HoloNaturalRow directData (192 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 192 1 207 (sortPair 3 12) 1
  · change directData.holoMaps[192]!.pairNumbers[1]! = 207
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 207 (sortPair 3 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 12) 0 8 0 4 192
      masks003 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[1]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index002 :
    HoloNaturalRow directData (192 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 192 2 1105 (sortPair 19 22) 1
  · change directData.holoMaps[192]!.pairNumbers[2]! = 1105
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 1105 (sortPair 19 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 22) 2 8 2 4 192
      masks019 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[2]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index003 :
    HoloNaturalRow directData (192 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 192 3 1420 (sortPair 26 29) 1
  · change directData.holoMaps[192]!.pairNumbers[3]! = 1420
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 1420 (sortPair 26 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 29) 2 10 2 6 192
      masks026 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[3]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index004 :
    HoloNaturalRow directData (192 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 192 4 1686 (sortPair 33 36) 1
  · change directData.holoMaps[192]!.pairNumbers[4]! = 1686
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 1686 (sortPair 33 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 36) 0 10 0 6 192
      masks033 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[4]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index005 :
    HoloNaturalRow directData (192 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 192 5 1903 (sortPair 40 43) 1
  · change directData.holoMaps[192]!.pairNumbers[5]! = 1903
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 1903 (sortPair 40 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 43) 1 8 1 4 192
      masks040 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[5]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index006 :
    HoloNaturalRow directData (192 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 192 6 2128 (sortPair 50 53) 1
  · change directData.holoMaps[192]!.pairNumbers[6]! = 2128
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 2128 (sortPair 50 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 53) 1 9 1 5 192
      masks050 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[6]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index007 :
    HoloNaturalRow directData (192 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 192 7 2253 (sortPair 60 63) 1
  · change directData.holoMaps[192]!.pairNumbers[7]! = 2253
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 2253 (sortPair 60 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 60 63) 0 9 0 5 192
      masks060 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[7]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index008 :
    HoloNaturalRow directData (192 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 192 8 144 (sortPair 2 13) (-1)
  · change directData.holoMaps[192]!.pairNumbers[8]! = 144
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 144 (sortPair 2 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 13) 8 8 8 4 192
      masks002 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[8]! = (-1)
    rw [holo_signs_code192]
    decide
  · exact Or.inr rfl

theorem holo_row_code192_index009 :
    HoloNaturalRow directData (192 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 192 9 80 (sortPair 1 14) (-1)
  · change directData.holoMaps[192]!.pairNumbers[9]! = 80
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 80 (sortPair 1 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 14) 8 0 8 12 192
      masks001 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[9]! = (-1)
    rw [holo_signs_code192]
    decide
  · exact Or.inr rfl

theorem holo_row_code192_index010 :
    HoloNaturalRow directData (192 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 192 10 449 (sortPair 7 8) (-1)
  · change directData.holoMaps[192]!.pairNumbers[10]! = 449
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 449 (sortPair 7 8) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 8) 4 8 4 4 192
      masks007 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[10]! = (-1)
    rw [holo_signs_code192]
    decide
  · exact Or.inr rfl

theorem holo_row_code192_index011 :
    HoloNaturalRow directData (192 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 192 11 269 (sortPair 4 11) (-1)
  · change directData.holoMaps[192]!.pairNumbers[11]! = 269
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 269 (sortPair 4 11) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 11) 4 0 4 12 192
      masks004 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[11]! = (-1)
    rw [holo_signs_code192]
    decide
  · exact Or.inr rfl

theorem holo_row_code192_index012 :
    HoloNaturalRow directData (192 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 192 12 330 (sortPair 5 10) 1
  · change directData.holoMaps[192]!.pairNumbers[12]! = 330
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 330 (sortPair 5 10) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 10) 12 0 12 12 192
      masks005 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[12]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_row_code192_index013 :
    HoloNaturalRow directData (192 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 192 13 390 (sortPair 6 9) 1
  · change directData.holoMaps[192]!.pairNumbers[13]! = 390
    rw [holo_numbers_code192]
    decide
  · exact row_decode_of_list_query directData 390 (sortPair 6 9) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 9) 12 8 12 4 192
      masks006 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[192]!.signs[13]! = 1
    rw [holo_signs_code192]
    decide
  · exact Or.inl rfl

theorem holo_rows_code192 :
    ∀ i : Fin ((holoCoordinates directData).gram 192).dimension,
      HoloRowSound directData (192 : Fin 256) i := by
  apply holo_rows_of_natural directData 192 14 holo_dimension_code192
  intro j
  fin_cases j
  · exact holo_row_code192_index000
  · exact holo_row_code192_index001
  · exact holo_row_code192_index002
  · exact holo_row_code192_index003
  · exact holo_row_code192_index004
  · exact holo_row_code192_index005
  · exact holo_row_code192_index006
  · exact holo_row_code192_index007
  · exact holo_row_code192_index008
  · exact holo_row_code192_index009
  · exact holo_row_code192_index010
  · exact holo_row_code192_index011
  · exact holo_row_code192_index012
  · exact holo_row_code192_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code192_index000 :
    MixedNaturalRow directData (192 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 192 0 15 (0,15) 1
  · change directData.mixedMaps[192]!.pairNumbers[0]! = 15
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,15) 0 0 0 12 192
      masks000 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[0]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index001 :
    MixedNaturalRow directData (192 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 192 1 213 (3,12) 1
  · change directData.mixedMaps[192]!.pairNumbers[1]! = 213
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,12) 0 8 0 4 192
      masks003 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[1]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index002 :
    MixedNaturalRow directData (192 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 192 2 1295 (19,22) 1
  · change directData.mixedMaps[192]!.pairNumbers[2]! = 1295
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,22) 2 8 2 4 192
      masks019 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[2]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index003 :
    MixedNaturalRow directData (192 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 192 3 1771 (26,29) 1
  · change directData.mixedMaps[192]!.pairNumbers[3]! = 1771
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,29) 2 10 2 6 192
      masks026 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[3]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index004 :
    MixedNaturalRow directData (192 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 192 4 2247 (33,36) 1
  · change directData.mixedMaps[192]!.pairNumbers[4]! = 2247
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,36) 0 10 0 6 192
      masks033 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[4]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index005 :
    MixedNaturalRow directData (192 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 192 5 2723 (40,43) 1
  · change directData.mixedMaps[192]!.pairNumbers[5]! = 2723
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,43) 1 8 1 4 192
      masks040 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[5]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index006 :
    MixedNaturalRow directData (192 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 192 6 3403 (50,53) 1
  · change directData.mixedMaps[192]!.pairNumbers[6]! = 3403
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,53) 1 9 1 5 192
      masks050 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[6]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index007 :
    MixedNaturalRow directData (192 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 192 7 4083 (60,63) 1
  · change directData.mixedMaps[192]!.pairNumbers[7]! = 4083
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,63) 0 9 0 5 192
      masks060 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[7]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index008 :
    MixedNaturalRow directData (192 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 192 8 147 (2,13) (-1)
  · change directData.mixedMaps[192]!.pairNumbers[8]! = 147
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,13) 8 8 8 4 192
      masks002 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[8]! = (-1)
    rw [mixed_signs_code192]
    decide
  · exact Or.inr rfl

theorem mixed_row_code192_index009 :
    MixedNaturalRow directData (192 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 192 9 81 (1,14) (-1)
  · change directData.mixedMaps[192]!.pairNumbers[9]! = 81
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,14) 8 0 8 12 192
      masks001 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[9]! = (-1)
    rw [mixed_signs_code192]
    decide
  · exact Or.inr rfl

theorem mixed_row_code192_index010 :
    MixedNaturalRow directData (192 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 192 10 807 (12,3) 1
  · change directData.mixedMaps[192]!.pairNumbers[10]! = 807
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,3) 0 4 0 8 192
      masks012 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[10]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index011 :
    MixedNaturalRow directData (192 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 192 11 1493 (22,19) 1
  · change directData.mixedMaps[192]!.pairNumbers[11]! = 1493
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,19) 2 4 2 8 192
      masks022 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[11]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index012 :
    MixedNaturalRow directData (192 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 192 12 1969 (29,26) 1
  · change directData.mixedMaps[192]!.pairNumbers[12]! = 1969
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,26) 2 6 2 10 192
      masks029 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[12]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index013 :
    MixedNaturalRow directData (192 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 192 13 2445 (36,33) 1
  · change directData.mixedMaps[192]!.pairNumbers[13]! = 2445
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,33) 0 6 0 10 192
      masks036 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[13]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index014 :
    MixedNaturalRow directData (192 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 192 14 2921 (43,40) 1
  · change directData.mixedMaps[192]!.pairNumbers[14]! = 2921
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,40) 1 4 1 8 192
      masks043 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[14]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index015 :
    MixedNaturalRow directData (192 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 192 15 3601 (53,50) 1
  · change directData.mixedMaps[192]!.pairNumbers[15]! = 3601
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,50) 1 5 1 9 192
      masks053 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[15]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index016 :
    MixedNaturalRow directData (192 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 192 16 4281 (63,60) 1
  · change directData.mixedMaps[192]!.pairNumbers[16]! = 4281
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,60) 0 5 0 9 192
      masks063 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[16]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index017 :
    MixedNaturalRow directData (192 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 192 17 1005 (15,0) 1
  · change directData.mixedMaps[192]!.pairNumbers[17]! = 1005
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,0) 0 12 0 0 192
      masks015 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[17]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index018 :
    MixedNaturalRow directData (192 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 192 18 939 (14,1) (-1)
  · change directData.mixedMaps[192]!.pairNumbers[18]! = 939
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,1) 8 12 8 0 192
      masks014 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[18]! = (-1)
    rw [mixed_signs_code192]
    decide
  · exact Or.inr rfl

theorem mixed_row_code192_index019 :
    MixedNaturalRow directData (192 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 192 19 873 (13,2) (-1)
  · change directData.mixedMaps[192]!.pairNumbers[19]! = 873
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,2) 8 4 8 8 192
      masks013 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[19]! = (-1)
    rw [mixed_signs_code192]
    decide
  · exact Or.inr rfl

theorem mixed_row_code192_index020 :
    MixedNaturalRow directData (192 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 192 20 543 (8,7) (-1)
  · change directData.mixedMaps[192]!.pairNumbers[20]! = 543
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,7) 4 4 4 8 192
      masks008 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[20]! = (-1)
    rw [mixed_signs_code192]
    decide
  · exact Or.inr rfl

theorem mixed_row_code192_index021 :
    MixedNaturalRow directData (192 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 192 21 741 (11,4) (-1)
  · change directData.mixedMaps[192]!.pairNumbers[21]! = 741
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,4) 4 12 4 0 192
      masks011 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[21]! = (-1)
    rw [mixed_signs_code192]
    decide
  · exact Or.inr rfl

theorem mixed_row_code192_index022 :
    MixedNaturalRow directData (192 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 192 22 675 (10,5) 1
  · change directData.mixedMaps[192]!.pairNumbers[22]! = 675
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,5) 12 12 12 0 192
      masks010 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[22]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index023 :
    MixedNaturalRow directData (192 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 192 23 609 (9,6) 1
  · change directData.mixedMaps[192]!.pairNumbers[23]! = 609
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,6) 12 4 12 8 192
      masks009 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[23]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index024 :
    MixedNaturalRow directData (192 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 192 24 279 (4,11) (-1)
  · change directData.mixedMaps[192]!.pairNumbers[24]! = 279
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,11) 4 0 4 12 192
      masks004 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[24]! = (-1)
    rw [mixed_signs_code192]
    decide
  · exact Or.inr rfl

theorem mixed_row_code192_index025 :
    MixedNaturalRow directData (192 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 192 25 477 (7,8) (-1)
  · change directData.mixedMaps[192]!.pairNumbers[25]! = 477
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,8) 4 8 4 4 192
      masks007 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[25]! = (-1)
    rw [mixed_signs_code192]
    decide
  · exact Or.inr rfl

theorem mixed_row_code192_index026 :
    MixedNaturalRow directData (192 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 192 26 411 (6,9) 1
  · change directData.mixedMaps[192]!.pairNumbers[26]! = 411
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,9) 12 8 12 4 192
      masks006 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[26]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_row_code192_index027 :
    MixedNaturalRow directData (192 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 192 27 345 (5,10) 1
  · change directData.mixedMaps[192]!.pairNumbers[27]! = 345
    rw [mixed_numbers_code192]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,10) 12 0 12 12 192
      masks005 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[192]!.signs[27]! = 1
    rw [mixed_signs_code192]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code192 :
    ∀ i : Fin ((mixedCoordinates directData).gram 192).dimension,
      MixedRowSound directData (192 : Fin 256) i := by
  apply mixed_rows_of_natural directData 192 28 mixed_dimension_code192
  intro j
  fin_cases j
  · exact mixed_row_code192_index000
  · exact mixed_row_code192_index001
  · exact mixed_row_code192_index002
  · exact mixed_row_code192_index003
  · exact mixed_row_code192_index004
  · exact mixed_row_code192_index005
  · exact mixed_row_code192_index006
  · exact mixed_row_code192_index007
  · exact mixed_row_code192_index008
  · exact mixed_row_code192_index009
  · exact mixed_row_code192_index010
  · exact mixed_row_code192_index011
  · exact mixed_row_code192_index012
  · exact mixed_row_code192_index013
  · exact mixed_row_code192_index014
  · exact mixed_row_code192_index015
  · exact mixed_row_code192_index016
  · exact mixed_row_code192_index017
  · exact mixed_row_code192_index018
  · exact mixed_row_code192_index019
  · exact mixed_row_code192_index020
  · exact mixed_row_code192_index021
  · exact mixed_row_code192_index022
  · exact mixed_row_code192_index023
  · exact mixed_row_code192_index024
  · exact mixed_row_code192_index025
  · exact mixed_row_code192_index026
  · exact mixed_row_code192_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
