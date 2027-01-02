/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart10
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart10.holo_row_code140_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code140_index000 :
    HoloNaturalRow directData (140 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 140 0 6 (sortPair 0 6) 1
  · change directData.holoMaps[140]!.pairNumbers[0]! = 6
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 6 (sortPair 0 6) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 6) 0 0 12 8 140
      masks000 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[0]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index001 :
    HoloNaturalRow directData (140 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 140 1 135 (sortPair 2 4) 1
  · change directData.holoMaps[140]!.pairNumbers[1]! = 135
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 135 (sortPair 2 4) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 4) 8 8 4 0 140
      masks002 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[1]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index002 :
    HoloNaturalRow directData (140 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 140 2 1055 (sortPair 18 20) 1
  · change directData.holoMaps[140]!.pairNumbers[2]! = 1055
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 1055 (sortPair 18 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 20) 10 8 6 0 140
      masks018 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[2]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index003 :
    HoloNaturalRow directData (140 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 140 3 1377 (sortPair 25 27) 1
  · change directData.holoMaps[140]!.pairNumbers[3]! = 1377
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 1377 (sortPair 25 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 27) 10 10 6 2 140
      masks025 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[3]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index004 :
    HoloNaturalRow directData (140 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 140 4 1650 (sortPair 32 34) 1
  · change directData.holoMaps[140]!.pairNumbers[4]! = 1650
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 1650 (sortPair 32 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 34) 8 10 4 2 140
      masks032 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[4]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index005 :
    HoloNaturalRow directData (140 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 140 5 1874 (sortPair 39 41) 1
  · change directData.holoMaps[140]!.pairNumbers[5]! = 1874
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 1874 (sortPair 39 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 41) 9 8 5 0 140
      masks039 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[5]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index006 :
    HoloNaturalRow directData (140 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 140 6 2109 (sortPair 49 51) 1
  · change directData.holoMaps[140]!.pairNumbers[6]! = 2109
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 2109 (sortPair 49 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 51) 9 9 5 1 140
      masks049 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[6]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index007 :
    HoloNaturalRow directData (140 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 140 7 2244 (sortPair 59 61) 1
  · change directData.holoMaps[140]!.pairNumbers[7]! = 2244
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 2244 (sortPair 59 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 59 61) 8 9 4 1 140
      masks059 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[7]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index008 :
    HoloNaturalRow directData (140 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 140 8 73 (sortPair 1 7) (-1)
  · change directData.holoMaps[140]!.pairNumbers[8]! = 73
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 73 (sortPair 1 7) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 7) 8 0 4 8 140
      masks001 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[8]! = (-1)
    rw [holo_signs_code140]
    decide
  · exact Or.inr rfl

theorem holo_row_code140_index009 :
    HoloNaturalRow directData (140 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 140 9 200 (sortPair 3 5) (-1)
  · change directData.holoMaps[140]!.pairNumbers[9]! = 200
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 200 (sortPair 3 5) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 5) 0 8 12 0 140
      masks003 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[9]! = (-1)
    rw [holo_signs_code140]
    decide
  · exact Or.inr rfl

theorem holo_row_code140_index010 :
    HoloNaturalRow directData (140 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 140 10 514 (sortPair 8 14) 1
  · change directData.holoMaps[140]!.pairNumbers[10]! = 514
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 514 (sortPair 8 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 14) 4 4 8 12 140
      masks008 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[10]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index011 :
    HoloNaturalRow directData (140 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 140 11 627 (sortPair 10 12) 1
  · change directData.holoMaps[140]!.pairNumbers[11]! = 627
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 627 (sortPair 10 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 12) 12 12 0 4 140
      masks010 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[11]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index012 :
    HoloNaturalRow directData (140 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 140 12 573 (sortPair 9 15) (-1)
  · change directData.holoMaps[140]!.pairNumbers[12]! = 573
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 573 (sortPair 9 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 15) 12 4 0 12 140
      masks009 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[12]! = (-1)
    rw [holo_signs_code140]
    decide
  · exact Or.inr rfl

theorem holo_row_code140_index013 :
    HoloNaturalRow directData (140 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 140 13 684 (sortPair 11 13) (-1)
  · change directData.holoMaps[140]!.pairNumbers[13]! = 684
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 684 (sortPair 11 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 13) 4 12 8 4 140
      masks011 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[13]! = (-1)
    rw [holo_signs_code140]
    decide
  · exact Or.inr rfl

theorem holo_rows_code140 :
    ∀ i : Fin ((holoCoordinates directData).gram 140).dimension,
      HoloRowSound directData (140 : Fin 256) i := by
  apply holo_rows_of_natural directData 140 14 holo_dimension_code140
  intro j
  fin_cases j
  · exact holo_row_code140_index000
  · exact holo_row_code140_index001
  · exact holo_row_code140_index002
  · exact holo_row_code140_index003
  · exact holo_row_code140_index004
  · exact holo_row_code140_index005
  · exact holo_row_code140_index006
  · exact holo_row_code140_index007
  · exact holo_row_code140_index008
  · exact holo_row_code140_index009
  · exact holo_row_code140_index010
  · exact holo_row_code140_index011
  · exact holo_row_code140_index012
  · exact holo_row_code140_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code140_index000 :
    MixedNaturalRow directData (140 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 140 0 6 (0,6) 1
  · change directData.mixedMaps[140]!.pairNumbers[0]! = 6
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,6) 0 0 12 8 140
      masks000 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[0]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index001 :
    MixedNaturalRow directData (140 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 140 1 138 (2,4) 1
  · change directData.mixedMaps[140]!.pairNumbers[1]! = 138
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,4) 8 8 4 0 140
      masks002 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[1]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index002 :
    MixedNaturalRow directData (140 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 140 2 1226 (18,20) 1
  · change directData.mixedMaps[140]!.pairNumbers[2]! = 1226
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,20) 10 8 6 0 140
      masks018 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[2]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index003 :
    MixedNaturalRow directData (140 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 140 3 1702 (25,27) 1
  · change directData.mixedMaps[140]!.pairNumbers[3]! = 1702
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,27) 10 10 6 2 140
      masks025 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[3]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index004 :
    MixedNaturalRow directData (140 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 140 4 2178 (32,34) 1
  · change directData.mixedMaps[140]!.pairNumbers[4]! = 2178
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,34) 8 10 4 2 140
      masks032 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[4]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index005 :
    MixedNaturalRow directData (140 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 140 5 2654 (39,41) 1
  · change directData.mixedMaps[140]!.pairNumbers[5]! = 2654
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,41) 9 8 5 0 140
      masks039 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[5]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index006 :
    MixedNaturalRow directData (140 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 140 6 3334 (49,51) 1
  · change directData.mixedMaps[140]!.pairNumbers[6]! = 3334
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,51) 9 9 5 1 140
      masks049 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[6]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index007 :
    MixedNaturalRow directData (140 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 140 7 4014 (59,61) 1
  · change directData.mixedMaps[140]!.pairNumbers[7]! = 4014
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,61) 8 9 4 1 140
      masks059 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[7]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index008 :
    MixedNaturalRow directData (140 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 140 8 74 (1,7) (-1)
  · change directData.mixedMaps[140]!.pairNumbers[8]! = 74
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,7) 8 0 4 8 140
      masks001 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[8]! = (-1)
    rw [mixed_signs_code140]
    decide
  · exact Or.inr rfl

theorem mixed_row_code140_index009 :
    MixedNaturalRow directData (140 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 140 9 206 (3,5) (-1)
  · change directData.mixedMaps[140]!.pairNumbers[9]! = 206
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,5) 0 8 12 0 140
      masks003 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[9]! = (-1)
    rw [mixed_signs_code140]
    decide
  · exact Or.inr rfl

theorem mixed_row_code140_index010 :
    MixedNaturalRow directData (140 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 140 10 270 (4,2) 1
  · change directData.mixedMaps[140]!.pairNumbers[10]! = 270
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,2) 4 0 8 8 140
      masks004 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[10]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index011 :
    MixedNaturalRow directData (140 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 140 11 1358 (20,18) 1
  · change directData.mixedMaps[140]!.pairNumbers[11]! = 1358
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,18) 6 0 10 8 140
      masks020 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[11]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index012 :
    MixedNaturalRow directData (140 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 140 12 1834 (27,25) 1
  · change directData.mixedMaps[140]!.pairNumbers[12]! = 1834
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,25) 6 2 10 10 140
      masks027 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[12]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index013 :
    MixedNaturalRow directData (140 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 140 13 2310 (34,32) 1
  · change directData.mixedMaps[140]!.pairNumbers[13]! = 2310
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,32) 4 2 8 10 140
      masks034 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[13]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index014 :
    MixedNaturalRow directData (140 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 140 14 2786 (41,39) 1
  · change directData.mixedMaps[140]!.pairNumbers[14]! = 2786
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,39) 5 0 9 8 140
      masks041 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[14]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index015 :
    MixedNaturalRow directData (140 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 140 15 3466 (51,49) 1
  · change directData.mixedMaps[140]!.pairNumbers[15]! = 3466
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,49) 5 1 9 9 140
      masks051 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[15]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index016 :
    MixedNaturalRow directData (140 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 140 16 4146 (61,59) 1
  · change directData.mixedMaps[140]!.pairNumbers[16]! = 4146
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,59) 4 1 8 9 140
      masks061 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[16]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index017 :
    MixedNaturalRow directData (140 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 140 17 402 (6,0) 1
  · change directData.mixedMaps[140]!.pairNumbers[17]! = 402
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,0) 12 8 0 0 140
      masks006 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[17]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index018 :
    MixedNaturalRow directData (140 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 140 18 338 (5,3) (-1)
  · change directData.mixedMaps[140]!.pairNumbers[18]! = 338
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,3) 12 0 0 8 140
      masks005 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[18]! = (-1)
    rw [mixed_signs_code140]
    decide
  · exact Or.inr rfl

theorem mixed_row_code140_index019 :
    MixedNaturalRow directData (140 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 140 19 470 (7,1) (-1)
  · change directData.mixedMaps[140]!.pairNumbers[19]! = 470
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,1) 4 8 8 0 140
      masks007 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[19]! = (-1)
    rw [mixed_signs_code140]
    decide
  · exact Or.inr rfl

theorem mixed_row_code140_index020 :
    MixedNaturalRow directData (140 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 140 20 550 (8,14) 1
  · change directData.mixedMaps[140]!.pairNumbers[20]! = 550
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,14) 4 4 8 12 140
      masks008 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[20]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index021 :
    MixedNaturalRow directData (140 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 140 21 682 (10,12) 1
  · change directData.mixedMaps[140]!.pairNumbers[21]! = 682
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,12) 12 12 0 4 140
      masks010 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[21]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index022 :
    MixedNaturalRow directData (140 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 140 22 618 (9,15) (-1)
  · change directData.mixedMaps[140]!.pairNumbers[22]! = 618
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,15) 12 4 0 12 140
      masks009 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[22]! = (-1)
    rw [mixed_signs_code140]
    decide
  · exact Or.inr rfl

theorem mixed_row_code140_index023 :
    MixedNaturalRow directData (140 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 140 23 750 (11,13) (-1)
  · change directData.mixedMaps[140]!.pairNumbers[23]! = 750
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,13) 4 12 8 4 140
      masks011 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[23]! = (-1)
    rw [mixed_signs_code140]
    decide
  · exact Or.inr rfl

theorem mixed_row_code140_index024 :
    MixedNaturalRow directData (140 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 140 24 814 (12,10) 1
  · change directData.mixedMaps[140]!.pairNumbers[24]! = 814
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,10) 0 4 12 12 140
      masks012 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[24]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index025 :
    MixedNaturalRow directData (140 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 140 25 946 (14,8) 1
  · change directData.mixedMaps[140]!.pairNumbers[25]! = 946
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,8) 8 12 4 4 140
      masks014 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[25]! = 1
    rw [mixed_signs_code140]
    decide
  · exact Or.inl rfl

theorem mixed_row_code140_index026 :
    MixedNaturalRow directData (140 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 140 26 882 (13,11) (-1)
  · change directData.mixedMaps[140]!.pairNumbers[26]! = 882
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,11) 8 4 4 12 140
      masks013 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[26]! = (-1)
    rw [mixed_signs_code140]
    decide
  · exact Or.inr rfl

theorem mixed_row_code140_index027 :
    MixedNaturalRow directData (140 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 140 27 1014 (15,9) (-1)
  · change directData.mixedMaps[140]!.pairNumbers[27]! = 1014
    rw [mixed_numbers_code140]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,9) 0 12 12 4 140
      masks015 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[140]!.signs[27]! = (-1)
    rw [mixed_signs_code140]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code140 :
    ∀ i : Fin ((mixedCoordinates directData).gram 140).dimension,
      MixedRowSound directData (140 : Fin 256) i := by
  apply mixed_rows_of_natural directData 140 28 mixed_dimension_code140
  intro j
  fin_cases j
  · exact mixed_row_code140_index000
  · exact mixed_row_code140_index001
  · exact mixed_row_code140_index002
  · exact mixed_row_code140_index003
  · exact mixed_row_code140_index004
  · exact mixed_row_code140_index005
  · exact mixed_row_code140_index006
  · exact mixed_row_code140_index007
  · exact mixed_row_code140_index008
  · exact mixed_row_code140_index009
  · exact mixed_row_code140_index010
  · exact mixed_row_code140_index011
  · exact mixed_row_code140_index012
  · exact mixed_row_code140_index013
  · exact mixed_row_code140_index014
  · exact mixed_row_code140_index015
  · exact mixed_row_code140_index016
  · exact mixed_row_code140_index017
  · exact mixed_row_code140_index018
  · exact mixed_row_code140_index019
  · exact mixed_row_code140_index020
  · exact mixed_row_code140_index021
  · exact mixed_row_code140_index022
  · exact mixed_row_code140_index023
  · exact mixed_row_code140_index024
  · exact mixed_row_code140_index025
  · exact mixed_row_code140_index026
  · exact mixed_row_code140_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
