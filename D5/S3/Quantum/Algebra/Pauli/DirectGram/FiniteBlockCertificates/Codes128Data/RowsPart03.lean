/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart03.holo_row_code132_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code132_index000 :
    HoloNaturalRow directData (132 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 132 0 7 (sortPair 0 7) 1
  · change directData.holoMaps[132]!.pairNumbers[0]! = 7
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 7 (sortPair 0 7) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 7) 0 0 4 8 132
      masks000 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[0]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index001 :
    HoloNaturalRow directData (132 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 132 1 199 (sortPair 3 4) 1
  · change directData.holoMaps[132]!.pairNumbers[1]! = 199
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 199 (sortPair 3 4) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 4) 0 8 4 0 132
      masks003 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[1]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index002 :
    HoloNaturalRow directData (132 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 132 2 1103 (sortPair 19 20) 1
  · change directData.holoMaps[132]!.pairNumbers[2]! = 1103
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 1103 (sortPair 19 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 20) 2 8 6 0 132
      masks019 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[2]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index003 :
    HoloNaturalRow directData (132 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 132 3 1418 (sortPair 26 27) 1
  · change directData.holoMaps[132]!.pairNumbers[3]! = 1418
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 1418 (sortPair 26 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 27) 2 10 6 2 132
      masks026 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[3]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index004 :
    HoloNaturalRow directData (132 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 132 4 1684 (sortPair 33 34) 1
  · change directData.holoMaps[132]!.pairNumbers[4]! = 1684
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 1684 (sortPair 33 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 34) 0 10 4 2 132
      masks033 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[4]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index005 :
    HoloNaturalRow directData (132 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 132 5 1901 (sortPair 40 41) 1
  · change directData.holoMaps[132]!.pairNumbers[5]! = 1901
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 1901 (sortPair 40 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 41) 1 8 5 0 132
      masks040 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[5]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index006 :
    HoloNaturalRow directData (132 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 132 6 2126 (sortPair 50 51) 1
  · change directData.holoMaps[132]!.pairNumbers[6]! = 2126
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 2126 (sortPair 50 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 51) 1 9 5 1 132
      masks050 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[6]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index007 :
    HoloNaturalRow directData (132 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 132 7 2251 (sortPair 60 61) 1
  · change directData.holoMaps[132]!.pairNumbers[7]! = 2251
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 2251 (sortPair 60 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 60 61) 0 9 4 1 132
      masks060 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[7]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index008 :
    HoloNaturalRow directData (132 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 132 8 136 (sortPair 2 5) (-1)
  · change directData.holoMaps[132]!.pairNumbers[8]! = 136
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 136 (sortPair 2 5) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 5) 8 8 12 0 132
      masks002 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[8]! = (-1)
    rw [holo_signs_code132]
    decide
  · exact Or.inr rfl

theorem holo_row_code132_index009 :
    HoloNaturalRow directData (132 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 132 9 72 (sortPair 1 6) (-1)
  · change directData.holoMaps[132]!.pairNumbers[9]! = 72
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 72 (sortPair 1 6) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 6) 8 0 12 8 132
      masks001 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[9]! = (-1)
    rw [holo_signs_code132]
    decide
  · exact Or.inr rfl

theorem holo_row_code132_index010 :
    HoloNaturalRow directData (132 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 132 10 515 (sortPair 8 15) 1
  · change directData.holoMaps[132]!.pairNumbers[10]! = 515
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 515 (sortPair 8 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 15) 4 4 0 12 132
      masks008 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[10]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index011 :
    HoloNaturalRow directData (132 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 132 11 683 (sortPair 11 12) 1
  · change directData.holoMaps[132]!.pairNumbers[11]! = 683
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 683 (sortPair 11 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 12) 4 12 0 4 132
      masks011 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[11]! = 1
    rw [holo_signs_code132]
    decide
  · exact Or.inl rfl

theorem holo_row_code132_index012 :
    HoloNaturalRow directData (132 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 132 12 628 (sortPair 10 13) (-1)
  · change directData.holoMaps[132]!.pairNumbers[12]! = 628
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 628 (sortPair 10 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 13) 12 12 8 4 132
      masks010 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[12]! = (-1)
    rw [holo_signs_code132]
    decide
  · exact Or.inr rfl

theorem holo_row_code132_index013 :
    HoloNaturalRow directData (132 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 132 13 572 (sortPair 9 14) (-1)
  · change directData.holoMaps[132]!.pairNumbers[13]! = 572
    rw [holo_numbers_code132]
    decide
  · exact row_decode_of_list_query directData 572 (sortPair 9 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 14) 12 4 8 12 132
      masks009 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[132]!.signs[13]! = (-1)
    rw [holo_signs_code132]
    decide
  · exact Or.inr rfl

theorem holo_rows_code132 :
    ∀ i : Fin ((holoCoordinates directData).gram 132).dimension,
      HoloRowSound directData (132 : Fin 256) i := by
  apply holo_rows_of_natural directData 132 14 holo_dimension_code132
  intro j
  fin_cases j
  · exact holo_row_code132_index000
  · exact holo_row_code132_index001
  · exact holo_row_code132_index002
  · exact holo_row_code132_index003
  · exact holo_row_code132_index004
  · exact holo_row_code132_index005
  · exact holo_row_code132_index006
  · exact holo_row_code132_index007
  · exact holo_row_code132_index008
  · exact holo_row_code132_index009
  · exact holo_row_code132_index010
  · exact holo_row_code132_index011
  · exact holo_row_code132_index012
  · exact holo_row_code132_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code132_index000 :
    MixedNaturalRow directData (132 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 132 0 7 (0,7) 1
  · change directData.mixedMaps[132]!.pairNumbers[0]! = 7
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,7) 0 0 4 8 132
      masks000 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[0]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index001 :
    MixedNaturalRow directData (132 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 132 1 205 (3,4) 1
  · change directData.mixedMaps[132]!.pairNumbers[1]! = 205
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,4) 0 8 4 0 132
      masks003 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[1]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index002 :
    MixedNaturalRow directData (132 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 132 2 1293 (19,20) 1
  · change directData.mixedMaps[132]!.pairNumbers[2]! = 1293
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,20) 2 8 6 0 132
      masks019 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[2]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index003 :
    MixedNaturalRow directData (132 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 132 3 1769 (26,27) 1
  · change directData.mixedMaps[132]!.pairNumbers[3]! = 1769
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,27) 2 10 6 2 132
      masks026 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[3]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index004 :
    MixedNaturalRow directData (132 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 132 4 2245 (33,34) 1
  · change directData.mixedMaps[132]!.pairNumbers[4]! = 2245
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,34) 0 10 4 2 132
      masks033 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[4]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index005 :
    MixedNaturalRow directData (132 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 132 5 2721 (40,41) 1
  · change directData.mixedMaps[132]!.pairNumbers[5]! = 2721
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,41) 1 8 5 0 132
      masks040 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[5]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index006 :
    MixedNaturalRow directData (132 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 132 6 3401 (50,51) 1
  · change directData.mixedMaps[132]!.pairNumbers[6]! = 3401
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,51) 1 9 5 1 132
      masks050 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[6]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index007 :
    MixedNaturalRow directData (132 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 132 7 4081 (60,61) 1
  · change directData.mixedMaps[132]!.pairNumbers[7]! = 4081
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,61) 0 9 4 1 132
      masks060 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[7]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index008 :
    MixedNaturalRow directData (132 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 132 8 139 (2,5) (-1)
  · change directData.mixedMaps[132]!.pairNumbers[8]! = 139
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,5) 8 8 12 0 132
      masks002 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[8]! = (-1)
    rw [mixed_signs_code132]
    decide
  · exact Or.inr rfl

theorem mixed_row_code132_index009 :
    MixedNaturalRow directData (132 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 132 9 73 (1,6) (-1)
  · change directData.mixedMaps[132]!.pairNumbers[9]! = 73
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,6) 8 0 12 8 132
      masks001 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[9]! = (-1)
    rw [mixed_signs_code132]
    decide
  · exact Or.inr rfl

theorem mixed_row_code132_index010 :
    MixedNaturalRow directData (132 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 132 10 271 (4,3) 1
  · change directData.mixedMaps[132]!.pairNumbers[10]! = 271
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,3) 4 0 0 8 132
      masks004 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[10]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index011 :
    MixedNaturalRow directData (132 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 132 11 1359 (20,19) 1
  · change directData.mixedMaps[132]!.pairNumbers[11]! = 1359
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,19) 6 0 2 8 132
      masks020 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[11]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index012 :
    MixedNaturalRow directData (132 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 132 12 1835 (27,26) 1
  · change directData.mixedMaps[132]!.pairNumbers[12]! = 1835
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,26) 6 2 2 10 132
      masks027 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[12]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index013 :
    MixedNaturalRow directData (132 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 132 13 2311 (34,33) 1
  · change directData.mixedMaps[132]!.pairNumbers[13]! = 2311
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,33) 4 2 0 10 132
      masks034 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[13]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index014 :
    MixedNaturalRow directData (132 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 132 14 2787 (41,40) 1
  · change directData.mixedMaps[132]!.pairNumbers[14]! = 2787
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,40) 5 0 1 8 132
      masks041 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[14]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index015 :
    MixedNaturalRow directData (132 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 132 15 3467 (51,50) 1
  · change directData.mixedMaps[132]!.pairNumbers[15]! = 3467
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,50) 5 1 1 9 132
      masks051 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[15]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index016 :
    MixedNaturalRow directData (132 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 132 16 4147 (61,60) 1
  · change directData.mixedMaps[132]!.pairNumbers[16]! = 4147
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,60) 4 1 0 9 132
      masks061 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[16]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index017 :
    MixedNaturalRow directData (132 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 132 17 469 (7,0) 1
  · change directData.mixedMaps[132]!.pairNumbers[17]! = 469
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,0) 4 8 0 0 132
      masks007 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[17]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index018 :
    MixedNaturalRow directData (132 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 132 18 403 (6,1) (-1)
  · change directData.mixedMaps[132]!.pairNumbers[18]! = 403
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,1) 12 8 8 0 132
      masks006 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[18]! = (-1)
    rw [mixed_signs_code132]
    decide
  · exact Or.inr rfl

theorem mixed_row_code132_index019 :
    MixedNaturalRow directData (132 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 132 19 337 (5,2) (-1)
  · change directData.mixedMaps[132]!.pairNumbers[19]! = 337
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,2) 12 0 8 8 132
      masks005 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[19]! = (-1)
    rw [mixed_signs_code132]
    decide
  · exact Or.inr rfl

theorem mixed_row_code132_index020 :
    MixedNaturalRow directData (132 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 132 20 551 (8,15) 1
  · change directData.mixedMaps[132]!.pairNumbers[20]! = 551
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,15) 4 4 0 12 132
      masks008 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[20]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index021 :
    MixedNaturalRow directData (132 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 132 21 749 (11,12) 1
  · change directData.mixedMaps[132]!.pairNumbers[21]! = 749
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,12) 4 12 0 4 132
      masks011 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[21]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index022 :
    MixedNaturalRow directData (132 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 132 22 683 (10,13) (-1)
  · change directData.mixedMaps[132]!.pairNumbers[22]! = 683
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,13) 12 12 8 4 132
      masks010 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[22]! = (-1)
    rw [mixed_signs_code132]
    decide
  · exact Or.inr rfl

theorem mixed_row_code132_index023 :
    MixedNaturalRow directData (132 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 132 23 617 (9,14) (-1)
  · change directData.mixedMaps[132]!.pairNumbers[23]! = 617
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,14) 12 4 8 12 132
      masks009 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[23]! = (-1)
    rw [mixed_signs_code132]
    decide
  · exact Or.inr rfl

theorem mixed_row_code132_index024 :
    MixedNaturalRow directData (132 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 132 24 815 (12,11) 1
  · change directData.mixedMaps[132]!.pairNumbers[24]! = 815
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,11) 0 4 4 12 132
      masks012 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[24]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index025 :
    MixedNaturalRow directData (132 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 132 25 1013 (15,8) 1
  · change directData.mixedMaps[132]!.pairNumbers[25]! = 1013
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,8) 0 12 4 4 132
      masks015 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[25]! = 1
    rw [mixed_signs_code132]
    decide
  · exact Or.inl rfl

theorem mixed_row_code132_index026 :
    MixedNaturalRow directData (132 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 132 26 947 (14,9) (-1)
  · change directData.mixedMaps[132]!.pairNumbers[26]! = 947
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,9) 8 12 12 4 132
      masks014 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[26]! = (-1)
    rw [mixed_signs_code132]
    decide
  · exact Or.inr rfl

theorem mixed_row_code132_index027 :
    MixedNaturalRow directData (132 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 132 27 881 (13,10) (-1)
  · change directData.mixedMaps[132]!.pairNumbers[27]! = 881
    rw [mixed_numbers_code132]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,10) 8 4 12 12 132
      masks013 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[132]!.signs[27]! = (-1)
    rw [mixed_signs_code132]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code132 :
    ∀ i : Fin ((mixedCoordinates directData).gram 132).dimension,
      MixedRowSound directData (132 : Fin 256) i := by
  apply mixed_rows_of_natural directData 132 28 mixed_dimension_code132
  intro j
  fin_cases j
  · exact mixed_row_code132_index000
  · exact mixed_row_code132_index001
  · exact mixed_row_code132_index002
  · exact mixed_row_code132_index003
  · exact mixed_row_code132_index004
  · exact mixed_row_code132_index005
  · exact mixed_row_code132_index006
  · exact mixed_row_code132_index007
  · exact mixed_row_code132_index008
  · exact mixed_row_code132_index009
  · exact mixed_row_code132_index010
  · exact mixed_row_code132_index011
  · exact mixed_row_code132_index012
  · exact mixed_row_code132_index013
  · exact mixed_row_code132_index014
  · exact mixed_row_code132_index015
  · exact mixed_row_code132_index016
  · exact mixed_row_code132_index017
  · exact mixed_row_code132_index018
  · exact mixed_row_code132_index019
  · exact mixed_row_code132_index020
  · exact mixed_row_code132_index021
  · exact mixed_row_code132_index022
  · exact mixed_row_code132_index023
  · exact mixed_row_code132_index024
  · exact mixed_row_code132_index025
  · exact mixed_row_code132_index026
  · exact mixed_row_code132_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
