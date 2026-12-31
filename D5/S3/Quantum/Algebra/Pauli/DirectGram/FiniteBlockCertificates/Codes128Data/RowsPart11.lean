/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart11
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart11.holo_row_code141_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code141_index000 :
    HoloNaturalRow directData (141 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 141 0 172 (sortPair 2 41) 1
  · change directData.holoMaps[141]!.pairNumbers[0]! = 172
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 172 (sortPair 2 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 41) 8 8 5 0 141
      masks002 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[0]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_row_code141_index001 :
    HoloNaturalRow directData (141 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 141 1 297 (sortPair 4 39) 1
  · change directData.holoMaps[141]!.pairNumbers[1]! = 297
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 297 (sortPair 4 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 39) 4 0 9 8 141
      masks004 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[1]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_row_code141_index002 :
    HoloNaturalRow directData (141 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 141 2 418 (sortPair 6 37) 1
  · change directData.holoMaps[141]!.pairNumbers[2]! = 418
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 418 (sortPair 6 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 37) 12 8 1 0 141
      masks006 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[2]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_row_code141_index003 :
    HoloNaturalRow directData (141 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 141 3 360 (sortPair 5 40) (-1)
  · change directData.holoMaps[141]!.pairNumbers[3]! = 360
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 360 (sortPair 5 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 40) 12 0 1 8 141
      masks005 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[3]! = (-1)
    rw [holo_signs_code141]
    decide
  · exact Or.inr rfl

theorem holo_row_code141_index004 :
    HoloNaturalRow directData (141 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 141 4 479 (sortPair 7 38) (-1)
  · change directData.holoMaps[141]!.pairNumbers[4]! = 479
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 479 (sortPair 7 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 38) 4 8 9 0 141
      masks007 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[4]! = (-1)
    rw [holo_signs_code141]
    decide
  · exact Or.inr rfl

theorem holo_row_code141_index005 :
    HoloNaturalRow directData (141 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 141 5 658 (sortPair 10 43) 1
  · change directData.holoMaps[141]!.pairNumbers[5]! = 658
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 658 (sortPair 10 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 43) 12 12 1 4 141
      masks010 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[5]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_row_code141_index006 :
    HoloNaturalRow directData (141 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 141 6 875 (sortPair 14 42) 1
  · change directData.holoMaps[141]!.pairNumbers[6]! = 875
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 875 (sortPair 14 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 42) 8 12 5 4 141
      masks014 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[6]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_row_code141_index007 :
    HoloNaturalRow directData (141 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 141 7 2119 (sortPair 49 61) 1
  · change directData.holoMaps[141]!.pairNumbers[7]! = 2119
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 2119 (sortPair 49 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 61) 9 9 4 1 141
      masks049 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[7]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_row_code141_index008 :
    HoloNaturalRow directData (141 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 141 8 2150 (sortPair 51 59) 1
  · change directData.holoMaps[141]!.pairNumbers[8]! = 2150
    rw [holo_numbers_code141]
    decide
  · exact row_decode_of_list_query directData 2150 (sortPair 51 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 59) 5 1 8 9 141
      masks051 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[141]!.signs[8]! = 1
    rw [holo_signs_code141]
    decide
  · exact Or.inl rfl

theorem holo_rows_code141 :
    ∀ i : Fin ((holoCoordinates directData).gram 141).dimension,
      HoloRowSound directData (141 : Fin 256) i := by
  apply holo_rows_of_natural directData 141 9 holo_dimension_code141
  intro j
  fin_cases j
  · exact holo_row_code141_index000
  · exact holo_row_code141_index001
  · exact holo_row_code141_index002
  · exact holo_row_code141_index003
  · exact holo_row_code141_index004
  · exact holo_row_code141_index005
  · exact holo_row_code141_index006
  · exact holo_row_code141_index007
  · exact holo_row_code141_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code141_index000 :
    MixedNaturalRow directData (141 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 141 0 175 (2,41) 1
  · change directData.mixedMaps[141]!.pairNumbers[0]! = 175
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,41) 8 8 5 0 141
      masks002 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[0]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index001 :
    MixedNaturalRow directData (141 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 141 1 307 (4,39) 1
  · change directData.mixedMaps[141]!.pairNumbers[1]! = 307
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,39) 4 0 9 8 141
      masks004 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[1]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index002 :
    MixedNaturalRow directData (141 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 141 2 439 (6,37) 1
  · change directData.mixedMaps[141]!.pairNumbers[2]! = 439
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,37) 12 8 1 0 141
      masks006 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[2]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index003 :
    MixedNaturalRow directData (141 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 141 3 375 (5,40) (-1)
  · change directData.mixedMaps[141]!.pairNumbers[3]! = 375
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,40) 12 0 1 8 141
      masks005 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[3]! = (-1)
    rw [mixed_signs_code141]
    decide
  · exact Or.inr rfl

theorem mixed_row_code141_index004 :
    MixedNaturalRow directData (141 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 141 4 507 (7,38) (-1)
  · change directData.mixedMaps[141]!.pairNumbers[4]! = 507
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,38) 4 8 9 0 141
      masks007 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[4]! = (-1)
    rw [mixed_signs_code141]
    decide
  · exact Or.inr rfl

theorem mixed_row_code141_index005 :
    MixedNaturalRow directData (141 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 141 5 713 (10,43) 1
  · change directData.mixedMaps[141]!.pairNumbers[5]! = 713
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,43) 12 12 1 4 141
      masks010 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[5]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index006 :
    MixedNaturalRow directData (141 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 141 6 980 (14,42) 1
  · change directData.mixedMaps[141]!.pairNumbers[6]! = 980
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,42) 8 12 5 4 141
      masks014 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[6]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index007 :
    MixedNaturalRow directData (141 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 141 7 2485 (37,6) 1
  · change directData.mixedMaps[141]!.pairNumbers[7]! = 2485
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,6) 1 0 12 8 141
      masks037 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[7]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index008 :
    MixedNaturalRow directData (141 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 141 8 2617 (39,4) 1
  · change directData.mixedMaps[141]!.pairNumbers[8]! = 2617
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,4) 9 8 4 0 141
      masks039 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[8]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index009 :
    MixedNaturalRow directData (141 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 141 9 2553 (38,7) (-1)
  · change directData.mixedMaps[141]!.pairNumbers[9]! = 2553
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,7) 9 0 4 8 141
      masks038 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[9]! = (-1)
    rw [mixed_signs_code141]
    decide
  · exact Or.inr rfl

theorem mixed_row_code141_index010 :
    MixedNaturalRow directData (141 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 141 10 2685 (40,5) (-1)
  · change directData.mixedMaps[141]!.pairNumbers[10]! = 2685
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,5) 1 8 12 0 141
      masks040 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[10]! = (-1)
    rw [mixed_signs_code141]
    decide
  · exact Or.inr rfl

theorem mixed_row_code141_index011 :
    MixedNaturalRow directData (141 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 141 11 2749 (41,2) 1
  · change directData.mixedMaps[141]!.pairNumbers[11]! = 2749
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,2) 5 0 8 8 141
      masks041 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[11]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index012 :
    MixedNaturalRow directData (141 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 141 12 2828 (42,14) 1
  · change directData.mixedMaps[141]!.pairNumbers[12]! = 2828
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,14) 5 4 8 12 141
      masks042 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[12]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index013 :
    MixedNaturalRow directData (141 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 141 13 2891 (43,10) 1
  · change directData.mixedMaps[141]!.pairNumbers[13]! = 2891
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,10) 1 4 12 12 141
      masks043 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[13]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index014 :
    MixedNaturalRow directData (141 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 141 14 3344 (49,61) 1
  · change directData.mixedMaps[141]!.pairNumbers[14]! = 3344
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,61) 9 9 4 1 141
      masks049 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[14]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index015 :
    MixedNaturalRow directData (141 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 141 15 3476 (51,59) 1
  · change directData.mixedMaps[141]!.pairNumbers[15]! = 3476
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,59) 5 1 8 9 141
      masks051 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[15]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index016 :
    MixedNaturalRow directData (141 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 141 16 4004 (59,51) 1
  · change directData.mixedMaps[141]!.pairNumbers[16]! = 4004
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,51) 8 9 5 1 141
      masks059 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[16]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_row_code141_index017 :
    MixedNaturalRow directData (141 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 141 17 4136 (61,49) 1
  · change directData.mixedMaps[141]!.pairNumbers[17]! = 4136
    rw [mixed_numbers_code141]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,49) 4 1 9 9 141
      masks061 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[141]!.signs[17]! = 1
    rw [mixed_signs_code141]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code141 :
    ∀ i : Fin ((mixedCoordinates directData).gram 141).dimension,
      MixedRowSound directData (141 : Fin 256) i := by
  apply mixed_rows_of_natural directData 141 18 mixed_dimension_code141
  intro j
  fin_cases j
  · exact mixed_row_code141_index000
  · exact mixed_row_code141_index001
  · exact mixed_row_code141_index002
  · exact mixed_row_code141_index003
  · exact mixed_row_code141_index004
  · exact mixed_row_code141_index005
  · exact mixed_row_code141_index006
  · exact mixed_row_code141_index007
  · exact mixed_row_code141_index008
  · exact mixed_row_code141_index009
  · exact mixed_row_code141_index010
  · exact mixed_row_code141_index011
  · exact mixed_row_code141_index012
  · exact mixed_row_code141_index013
  · exact mixed_row_code141_index014
  · exact mixed_row_code141_index015
  · exact mixed_row_code141_index016
  · exact mixed_row_code141_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
