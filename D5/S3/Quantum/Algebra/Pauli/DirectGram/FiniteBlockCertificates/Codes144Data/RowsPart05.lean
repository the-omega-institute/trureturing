/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart05.holo_row_code149_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code149_index000 :
    HoloNaturalRow directData (149 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 149 0 246 (sortPair 3 51) 1
  · change directData.holoMaps[149]!.pairNumbers[0]! = 246
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 246 (sortPair 3 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 51) 0 8 5 1 149
      masks003 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[0]! = 1
    rw [holo_signs_code149]
    decide
  · exact Or.inl rfl

theorem holo_row_code149_index001 :
    HoloNaturalRow directData (149 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 149 1 308 (sortPair 4 50) 1
  · change directData.holoMaps[149]!.pairNumbers[1]! = 308
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 308 (sortPair 4 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 50) 4 0 1 9 149
      masks004 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[1]! = 1
    rw [holo_signs_code149]
    decide
  · exact Or.inl rfl

theorem holo_row_code149_index002 :
    HoloNaturalRow directData (149 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 149 2 488 (sortPair 7 47) 1
  · change directData.holoMaps[149]!.pairNumbers[2]! = 488
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 488 (sortPair 7 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 47) 4 8 1 1 149
      masks007 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[2]! = 1
    rw [holo_signs_code149]
    decide
  · exact Or.inl rfl

theorem holo_row_code149_index003 :
    HoloNaturalRow directData (149 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 149 3 429 (sortPair 6 48) (-1)
  · change directData.holoMaps[149]!.pairNumbers[3]! = 429
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 429 (sortPair 6 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 48) 12 8 9 1 149
      masks006 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[3]! = (-1)
    rw [holo_signs_code149]
    decide
  · exact Or.inr rfl

theorem holo_row_code149_index004 :
    HoloNaturalRow directData (149 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 149 4 369 (sortPair 5 49) (-1)
  · change directData.holoMaps[149]!.pairNumbers[4]! = 369
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 369 (sortPair 5 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 49) 12 0 9 9 149
      masks005 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[4]! = (-1)
    rw [holo_signs_code149]
    decide
  · exact Or.inr rfl

theorem holo_row_code149_index005 :
    HoloNaturalRow directData (149 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 149 5 724 (sortPair 11 53) 1
  · change directData.holoMaps[149]!.pairNumbers[5]! = 724
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 724 (sortPair 11 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 53) 4 12 1 5 149
      masks011 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[5]! = 1
    rw [holo_signs_code149]
    decide
  · exact Or.inl rfl

theorem holo_row_code149_index006 :
    HoloNaturalRow directData (149 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 149 6 937 (sortPair 15 52) 1
  · change directData.holoMaps[149]!.pairNumbers[6]! = 937
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 937 (sortPair 15 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 52) 0 12 5 5 149
      masks015 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[6]! = 1
    rw [holo_signs_code149]
    decide
  · exact Or.inl rfl

theorem holo_row_code149_index007 :
    HoloNaturalRow directData (149 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 149 7 1921 (sortPair 40 61) (-1)
  · change directData.holoMaps[149]!.pairNumbers[7]! = 1921
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 1921 (sortPair 40 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 61) 1 8 4 1 149
      masks040 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[7]! = (-1)
    rw [holo_signs_code149]
    decide
  · exact Or.inr rfl

theorem holo_row_code149_index008 :
    HoloNaturalRow directData (149 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 149 8 1946 (sortPair 41 60) (-1)
  · change directData.holoMaps[149]!.pairNumbers[8]! = 1946
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 1946 (sortPair 41 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 60) 5 0 0 9 149
      masks041 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[8]! = (-1)
    rw [holo_signs_code149]
    decide
  · exact Or.inr rfl

theorem holo_rows_code149 :
    ∀ i : Fin ((holoCoordinates directData).gram 149).dimension,
      HoloRowSound directData (149 : Fin 256) i := by
  apply holo_rows_of_natural directData 149 9 holo_dimension_code149
  intro j
  fin_cases j
  · exact holo_row_code149_index000
  · exact holo_row_code149_index001
  · exact holo_row_code149_index002
  · exact holo_row_code149_index003
  · exact holo_row_code149_index004
  · exact holo_row_code149_index005
  · exact holo_row_code149_index006
  · exact holo_row_code149_index007
  · exact holo_row_code149_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code149_index000 :
    MixedNaturalRow directData (149 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 149 0 252 (3,51) 1
  · change directData.mixedMaps[149]!.pairNumbers[0]! = 252
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,51) 0 8 5 1 149
      masks003 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[0]! = 1
    rw [mixed_signs_code149]
    decide
  · exact Or.inl rfl

theorem mixed_row_code149_index001 :
    MixedNaturalRow directData (149 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 149 1 318 (4,50) 1
  · change directData.mixedMaps[149]!.pairNumbers[1]! = 318
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,50) 4 0 1 9 149
      masks004 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[1]! = 1
    rw [mixed_signs_code149]
    decide
  · exact Or.inl rfl

theorem mixed_row_code149_index002 :
    MixedNaturalRow directData (149 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 149 2 516 (7,47) 1
  · change directData.mixedMaps[149]!.pairNumbers[2]! = 516
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,47) 4 8 1 1 149
      masks007 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[2]! = 1
    rw [mixed_signs_code149]
    decide
  · exact Or.inl rfl

theorem mixed_row_code149_index003 :
    MixedNaturalRow directData (149 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 149 3 450 (6,48) (-1)
  · change directData.mixedMaps[149]!.pairNumbers[3]! = 450
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,48) 12 8 9 1 149
      masks006 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[3]! = (-1)
    rw [mixed_signs_code149]
    decide
  · exact Or.inr rfl

theorem mixed_row_code149_index004 :
    MixedNaturalRow directData (149 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 149 4 384 (5,49) (-1)
  · change directData.mixedMaps[149]!.pairNumbers[4]! = 384
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,49) 12 0 9 9 149
      masks005 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[4]! = (-1)
    rw [mixed_signs_code149]
    decide
  · exact Or.inr rfl

theorem mixed_row_code149_index005 :
    MixedNaturalRow directData (149 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 149 5 790 (11,53) 1
  · change directData.mixedMaps[149]!.pairNumbers[5]! = 790
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,53) 4 12 1 5 149
      masks011 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[5]! = 1
    rw [mixed_signs_code149]
    decide
  · exact Or.inl rfl

theorem mixed_row_code149_index006 :
    MixedNaturalRow directData (149 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 149 6 1057 (15,52) 1
  · change directData.mixedMaps[149]!.pairNumbers[6]! = 1057
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,52) 0 12 5 5 149
      masks015 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[6]! = 1
    rw [mixed_signs_code149]
    decide
  · exact Or.inl rfl

theorem mixed_row_code149_index007 :
    MixedNaturalRow directData (149 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 149 7 3156 (47,7) 1
  · change directData.mixedMaps[149]!.pairNumbers[7]! = 3156
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,7) 1 1 4 8 149
      masks047 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[7]! = 1
    rw [mixed_signs_code149]
    decide
  · exact Or.inl rfl

theorem mixed_row_code149_index008 :
    MixedNaturalRow directData (149 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 149 8 3354 (50,4) 1
  · change directData.mixedMaps[149]!.pairNumbers[8]! = 3354
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,4) 1 9 4 0 149
      masks050 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[8]! = 1
    rw [mixed_signs_code149]
    decide
  · exact Or.inl rfl

theorem mixed_row_code149_index009 :
    MixedNaturalRow directData (149 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 149 9 3288 (49,5) (-1)
  · change directData.mixedMaps[149]!.pairNumbers[9]! = 3288
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,5) 9 9 12 0 149
      masks049 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[9]! = (-1)
    rw [mixed_signs_code149]
    decide
  · exact Or.inr rfl

theorem mixed_row_code149_index010 :
    MixedNaturalRow directData (149 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 149 10 3222 (48,6) (-1)
  · change directData.mixedMaps[149]!.pairNumbers[10]! = 3222
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,6) 9 1 12 8 149
      masks048 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[10]! = (-1)
    rw [mixed_signs_code149]
    decide
  · exact Or.inr rfl

theorem mixed_row_code149_index011 :
    MixedNaturalRow directData (149 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 149 11 3420 (51,3) 1
  · change directData.mixedMaps[149]!.pairNumbers[11]! = 3420
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,3) 5 1 0 8 149
      masks051 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[11]! = 1
    rw [mixed_signs_code149]
    decide
  · exact Or.inl rfl

theorem mixed_row_code149_index012 :
    MixedNaturalRow directData (149 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 149 12 3499 (52,15) 1
  · change directData.mixedMaps[149]!.pairNumbers[12]! = 3499
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,15) 5 5 0 12 149
      masks052 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[12]! = 1
    rw [mixed_signs_code149]
    decide
  · exact Or.inl rfl

theorem mixed_row_code149_index013 :
    MixedNaturalRow directData (149 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 149 13 3562 (53,11) 1
  · change directData.mixedMaps[149]!.pairNumbers[13]! = 3562
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,11) 1 5 4 12 149
      masks053 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[13]! = 1
    rw [mixed_signs_code149]
    decide
  · exact Or.inl rfl

theorem mixed_row_code149_index014 :
    MixedNaturalRow directData (149 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 149 14 2741 (40,61) (-1)
  · change directData.mixedMaps[149]!.pairNumbers[14]! = 2741
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,61) 1 8 4 1 149
      masks040 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[14]! = (-1)
    rw [mixed_signs_code149]
    decide
  · exact Or.inr rfl

theorem mixed_row_code149_index015 :
    MixedNaturalRow directData (149 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 149 15 2807 (41,60) (-1)
  · change directData.mixedMaps[149]!.pairNumbers[15]! = 2807
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,60) 5 0 0 9 149
      masks041 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[15]! = (-1)
    rw [mixed_signs_code149]
    decide
  · exact Or.inr rfl

theorem mixed_row_code149_index016 :
    MixedNaturalRow directData (149 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 149 16 4061 (60,41) (-1)
  · change directData.mixedMaps[149]!.pairNumbers[16]! = 4061
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,41) 0 9 5 0 149
      masks060 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[16]! = (-1)
    rw [mixed_signs_code149]
    decide
  · exact Or.inr rfl

theorem mixed_row_code149_index017 :
    MixedNaturalRow directData (149 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 149 17 4127 (61,40) (-1)
  · change directData.mixedMaps[149]!.pairNumbers[17]! = 4127
    rw [mixed_numbers_code149]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,40) 4 1 1 8 149
      masks061 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[149]!.signs[17]! = (-1)
    rw [mixed_signs_code149]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code149 :
    ∀ i : Fin ((mixedCoordinates directData).gram 149).dimension,
      MixedRowSound directData (149 : Fin 256) i := by
  apply mixed_rows_of_natural directData 149 18 mixed_dimension_code149
  intro j
  fin_cases j
  · exact mixed_row_code149_index000
  · exact mixed_row_code149_index001
  · exact mixed_row_code149_index002
  · exact mixed_row_code149_index003
  · exact mixed_row_code149_index004
  · exact mixed_row_code149_index005
  · exact mixed_row_code149_index006
  · exact mixed_row_code149_index007
  · exact mixed_row_code149_index008
  · exact mixed_row_code149_index009
  · exact mixed_row_code149_index010
  · exact mixed_row_code149_index011
  · exact mixed_row_code149_index012
  · exact mixed_row_code149_index013
  · exact mixed_row_code149_index014
  · exact mixed_row_code149_index015
  · exact mixed_row_code149_index016
  · exact mixed_row_code149_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
