/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart04
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart04.holo_row_code133_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code133_index000 :
    HoloNaturalRow directData (133 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 133 0 236 (sortPair 3 41) 1
  · change directData.holoMaps[133]!.pairNumbers[0]! = 236
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 236 (sortPair 3 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 41) 0 8 5 0 133
      masks003 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[0]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_row_code133_index001 :
    HoloNaturalRow directData (133 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 133 1 298 (sortPair 4 40) 1
  · change directData.holoMaps[133]!.pairNumbers[1]! = 298
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 298 (sortPair 4 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 40) 4 0 1 8 133
      masks004 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[1]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_row_code133_index002 :
    HoloNaturalRow directData (133 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 133 2 478 (sortPair 7 37) 1
  · change directData.holoMaps[133]!.pairNumbers[2]! = 478
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 478 (sortPair 7 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 37) 4 8 1 0 133
      masks007 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[2]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_row_code133_index003 :
    HoloNaturalRow directData (133 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 133 3 419 (sortPair 6 38) (-1)
  · change directData.holoMaps[133]!.pairNumbers[3]! = 419
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 419 (sortPair 6 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 38) 12 8 9 0 133
      masks006 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[3]! = (-1)
    rw [holo_signs_code133]
    decide
  · exact Or.inr rfl

theorem holo_row_code133_index004 :
    HoloNaturalRow directData (133 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 133 4 359 (sortPair 5 39) (-1)
  · change directData.holoMaps[133]!.pairNumbers[4]! = 359
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 359 (sortPair 5 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 39) 12 0 9 8 133
      masks005 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[4]! = (-1)
    rw [holo_signs_code133]
    decide
  · exact Or.inr rfl

theorem holo_row_code133_index005 :
    HoloNaturalRow directData (133 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 133 5 714 (sortPair 11 43) 1
  · change directData.holoMaps[133]!.pairNumbers[5]! = 714
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 714 (sortPair 11 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 43) 4 12 1 4 133
      masks011 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[5]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_row_code133_index006 :
    HoloNaturalRow directData (133 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 133 6 927 (sortPair 15 42) 1
  · change directData.holoMaps[133]!.pairNumbers[6]! = 927
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 927 (sortPair 15 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 42) 0 12 5 4 133
      masks015 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[6]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_row_code133_index007 :
    HoloNaturalRow directData (133 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 133 7 2136 (sortPair 50 61) 1
  · change directData.holoMaps[133]!.pairNumbers[7]! = 2136
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 2136 (sortPair 50 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 61) 1 9 4 1 133
      masks050 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[7]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_row_code133_index008 :
    HoloNaturalRow directData (133 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 133 8 2151 (sortPair 51 60) 1
  · change directData.holoMaps[133]!.pairNumbers[8]! = 2151
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 2151 (sortPair 51 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 60) 5 1 0 9 133
      masks051 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[8]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_rows_code133 :
    ∀ i : Fin ((holoCoordinates directData).gram 133).dimension,
      HoloRowSound directData (133 : Fin 256) i := by
  apply holo_rows_of_natural directData 133 9 holo_dimension_code133
  intro j
  fin_cases j
  · exact holo_row_code133_index000
  · exact holo_row_code133_index001
  · exact holo_row_code133_index002
  · exact holo_row_code133_index003
  · exact holo_row_code133_index004
  · exact holo_row_code133_index005
  · exact holo_row_code133_index006
  · exact holo_row_code133_index007
  · exact holo_row_code133_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code133_index000 :
    MixedNaturalRow directData (133 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 133 0 242 (3,41) 1
  · change directData.mixedMaps[133]!.pairNumbers[0]! = 242
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,41) 0 8 5 0 133
      masks003 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[0]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index001 :
    MixedNaturalRow directData (133 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 133 1 308 (4,40) 1
  · change directData.mixedMaps[133]!.pairNumbers[1]! = 308
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,40) 4 0 1 8 133
      masks004 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[1]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index002 :
    MixedNaturalRow directData (133 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 133 2 506 (7,37) 1
  · change directData.mixedMaps[133]!.pairNumbers[2]! = 506
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,37) 4 8 1 0 133
      masks007 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[2]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index003 :
    MixedNaturalRow directData (133 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 133 3 440 (6,38) (-1)
  · change directData.mixedMaps[133]!.pairNumbers[3]! = 440
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,38) 12 8 9 0 133
      masks006 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[3]! = (-1)
    rw [mixed_signs_code133]
    decide
  · exact Or.inr rfl

theorem mixed_row_code133_index004 :
    MixedNaturalRow directData (133 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 133 4 374 (5,39) (-1)
  · change directData.mixedMaps[133]!.pairNumbers[4]! = 374
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,39) 12 0 9 8 133
      masks005 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[4]! = (-1)
    rw [mixed_signs_code133]
    decide
  · exact Or.inr rfl

theorem mixed_row_code133_index005 :
    MixedNaturalRow directData (133 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 133 5 780 (11,43) 1
  · change directData.mixedMaps[133]!.pairNumbers[5]! = 780
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,43) 4 12 1 4 133
      masks011 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[5]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index006 :
    MixedNaturalRow directData (133 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 133 6 1047 (15,42) 1
  · change directData.mixedMaps[133]!.pairNumbers[6]! = 1047
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,42) 0 12 5 4 133
      masks015 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[6]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index007 :
    MixedNaturalRow directData (133 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 133 7 2486 (37,7) 1
  · change directData.mixedMaps[133]!.pairNumbers[7]! = 2486
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,7) 1 0 4 8 133
      masks037 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[7]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index008 :
    MixedNaturalRow directData (133 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 133 8 2684 (40,4) 1
  · change directData.mixedMaps[133]!.pairNumbers[8]! = 2684
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,4) 1 8 4 0 133
      masks040 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[8]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index009 :
    MixedNaturalRow directData (133 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 133 9 2618 (39,5) (-1)
  · change directData.mixedMaps[133]!.pairNumbers[9]! = 2618
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,5) 9 8 12 0 133
      masks039 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[9]! = (-1)
    rw [mixed_signs_code133]
    decide
  · exact Or.inr rfl

theorem mixed_row_code133_index010 :
    MixedNaturalRow directData (133 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 133 10 2552 (38,6) (-1)
  · change directData.mixedMaps[133]!.pairNumbers[10]! = 2552
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,6) 9 0 12 8 133
      masks038 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[10]! = (-1)
    rw [mixed_signs_code133]
    decide
  · exact Or.inr rfl

theorem mixed_row_code133_index011 :
    MixedNaturalRow directData (133 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 133 11 2750 (41,3) 1
  · change directData.mixedMaps[133]!.pairNumbers[11]! = 2750
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,3) 5 0 0 8 133
      masks041 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[11]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index012 :
    MixedNaturalRow directData (133 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 133 12 2829 (42,15) 1
  · change directData.mixedMaps[133]!.pairNumbers[12]! = 2829
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,15) 5 4 0 12 133
      masks042 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[12]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index013 :
    MixedNaturalRow directData (133 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 133 13 2892 (43,11) 1
  · change directData.mixedMaps[133]!.pairNumbers[13]! = 2892
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,11) 1 4 4 12 133
      masks043 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[13]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index014 :
    MixedNaturalRow directData (133 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 133 14 3411 (50,61) 1
  · change directData.mixedMaps[133]!.pairNumbers[14]! = 3411
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,61) 1 9 4 1 133
      masks050 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[14]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index015 :
    MixedNaturalRow directData (133 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 133 15 3477 (51,60) 1
  · change directData.mixedMaps[133]!.pairNumbers[15]! = 3477
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,60) 5 1 0 9 133
      masks051 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[15]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index016 :
    MixedNaturalRow directData (133 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 133 16 4071 (60,51) 1
  · change directData.mixedMaps[133]!.pairNumbers[16]! = 4071
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,51) 0 9 5 1 133
      masks060 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[16]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_row_code133_index017 :
    MixedNaturalRow directData (133 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 133 17 4137 (61,50) 1
  · change directData.mixedMaps[133]!.pairNumbers[17]! = 4137
    rw [mixed_numbers_code133]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,50) 4 1 1 9 133
      masks061 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[133]!.signs[17]! = 1
    rw [mixed_signs_code133]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code133 :
    ∀ i : Fin ((mixedCoordinates directData).gram 133).dimension,
      MixedRowSound directData (133 : Fin 256) i := by
  apply mixed_rows_of_natural directData 133 18 mixed_dimension_code133
  intro j
  fin_cases j
  · exact mixed_row_code133_index000
  · exact mixed_row_code133_index001
  · exact mixed_row_code133_index002
  · exact mixed_row_code133_index003
  · exact mixed_row_code133_index004
  · exact mixed_row_code133_index005
  · exact mixed_row_code133_index006
  · exact mixed_row_code133_index007
  · exact mixed_row_code133_index008
  · exact mixed_row_code133_index009
  · exact mixed_row_code133_index010
  · exact mixed_row_code133_index011
  · exact mixed_row_code133_index012
  · exact mixed_row_code133_index013
  · exact mixed_row_code133_index014
  · exact mixed_row_code133_index015
  · exact mixed_row_code133_index016
  · exact mixed_row_code133_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
