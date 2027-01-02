/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart09
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart09.holo_row_code201_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code201_index000 :
    HoloNaturalRow directData (201 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 201 0 174 (sortPair 2 43) 1
  · change directData.holoMaps[201]!.pairNumbers[0]! = 174
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 174 (sortPair 2 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 43) 8 8 1 4 201
      masks002 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[0]! = 1
    rw [holo_signs_code201]
    decide
  · exact Or.inl rfl

theorem holo_row_code201_index001 :
    HoloNaturalRow directData (201 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 201 1 765 (sortPair 12 39) 1
  · change directData.holoMaps[201]!.pairNumbers[1]! = 765
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 765 (sortPair 12 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 39) 0 4 9 8 201
      masks012 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[1]! = 1
    rw [holo_signs_code201]
    decide
  · exact Or.inl rfl

theorem holo_row_code201_index002 :
    HoloNaturalRow directData (201 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 201 2 870 (sortPair 14 37) 1
  · change directData.holoMaps[201]!.pairNumbers[2]! = 870
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 870 (sortPair 14 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 37) 8 12 1 0 201
      masks014 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[2]! = 1
    rw [holo_signs_code201]
    decide
  · exact Or.inl rfl

theorem holo_row_code201_index003 :
    HoloNaturalRow directData (201 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 201 3 820 (sortPair 13 40) (-1)
  · change directData.holoMaps[201]!.pairNumbers[3]! = 820
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 820 (sortPair 13 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 40) 8 4 1 8 201
      masks013 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[3]! = (-1)
    rw [holo_signs_code201]
    decide
  · exact Or.inr rfl

theorem holo_row_code201_index004 :
    HoloNaturalRow directData (201 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 201 4 923 (sortPair 15 38) (-1)
  · change directData.holoMaps[201]!.pairNumbers[4]! = 923
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 923 (sortPair 15 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 38) 0 12 9 0 201
      masks015 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[4]! = (-1)
    rw [holo_signs_code201]
    decide
  · exact Or.inr rfl

theorem holo_row_code201_index005 :
    HoloNaturalRow directData (201 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 201 5 656 (sortPair 10 41) (-1)
  · change directData.holoMaps[201]!.pairNumbers[5]! = 656
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 656 (sortPair 10 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 41) 12 12 5 0 201
      masks010 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[5]! = (-1)
    rw [holo_signs_code201]
    decide
  · exact Or.inr rfl

theorem holo_row_code201_index006 :
    HoloNaturalRow directData (201 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 201 6 423 (sortPair 6 42) (-1)
  · change directData.holoMaps[201]!.pairNumbers[6]! = 423
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 423 (sortPair 6 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 42) 12 8 5 4 201
      masks006 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[6]! = (-1)
    rw [holo_signs_code201]
    decide
  · exact Or.inr rfl

theorem holo_row_code201_index007 :
    HoloNaturalRow directData (201 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 201 7 2121 (sortPair 49 63) 1
  · change directData.holoMaps[201]!.pairNumbers[7]! = 2121
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 2121 (sortPair 49 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 63) 9 9 0 5 201
      masks049 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[7]! = 1
    rw [holo_signs_code201]
    decide
  · exact Or.inl rfl

theorem holo_row_code201_index008 :
    HoloNaturalRow directData (201 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 201 8 2179 (sortPair 53 59) 1
  · change directData.holoMaps[201]!.pairNumbers[8]! = 2179
    rw [holo_numbers_code201]
    decide
  · exact row_decode_of_list_query directData 2179 (sortPair 53 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 59) 1 5 8 9 201
      masks053 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[201]!.signs[8]! = 1
    rw [holo_signs_code201]
    decide
  · exact Or.inl rfl

theorem holo_rows_code201 :
    ∀ i : Fin ((holoCoordinates directData).gram 201).dimension,
      HoloRowSound directData (201 : Fin 256) i := by
  apply holo_rows_of_natural directData 201 9 holo_dimension_code201
  intro j
  fin_cases j
  · exact holo_row_code201_index000
  · exact holo_row_code201_index001
  · exact holo_row_code201_index002
  · exact holo_row_code201_index003
  · exact holo_row_code201_index004
  · exact holo_row_code201_index005
  · exact holo_row_code201_index006
  · exact holo_row_code201_index007
  · exact holo_row_code201_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code201_index000 :
    MixedNaturalRow directData (201 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 201 0 177 (2,43) 1
  · change directData.mixedMaps[201]!.pairNumbers[0]! = 177
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,43) 8 8 1 4 201
      masks002 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[0]! = 1
    rw [mixed_signs_code201]
    decide
  · exact Or.inl rfl

theorem mixed_row_code201_index001 :
    MixedNaturalRow directData (201 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 201 1 843 (12,39) 1
  · change directData.mixedMaps[201]!.pairNumbers[1]! = 843
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,39) 0 4 9 8 201
      masks012 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[1]! = 1
    rw [mixed_signs_code201]
    decide
  · exact Or.inl rfl

theorem mixed_row_code201_index002 :
    MixedNaturalRow directData (201 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 201 2 975 (14,37) 1
  · change directData.mixedMaps[201]!.pairNumbers[2]! = 975
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,37) 8 12 1 0 201
      masks014 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[2]! = 1
    rw [mixed_signs_code201]
    decide
  · exact Or.inl rfl

theorem mixed_row_code201_index003 :
    MixedNaturalRow directData (201 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 201 3 911 (13,40) (-1)
  · change directData.mixedMaps[201]!.pairNumbers[3]! = 911
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,40) 8 4 1 8 201
      masks013 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[3]! = (-1)
    rw [mixed_signs_code201]
    decide
  · exact Or.inr rfl

theorem mixed_row_code201_index004 :
    MixedNaturalRow directData (201 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 201 4 1043 (15,38) (-1)
  · change directData.mixedMaps[201]!.pairNumbers[4]! = 1043
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,38) 0 12 9 0 201
      masks015 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[4]! = (-1)
    rw [mixed_signs_code201]
    decide
  · exact Or.inr rfl

theorem mixed_row_code201_index005 :
    MixedNaturalRow directData (201 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 201 5 711 (10,41) (-1)
  · change directData.mixedMaps[201]!.pairNumbers[5]! = 711
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,41) 12 12 5 0 201
      masks010 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[5]! = (-1)
    rw [mixed_signs_code201]
    decide
  · exact Or.inr rfl

theorem mixed_row_code201_index006 :
    MixedNaturalRow directData (201 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 201 6 444 (6,42) (-1)
  · change directData.mixedMaps[201]!.pairNumbers[6]! = 444
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,42) 12 8 5 4 201
      masks006 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[6]! = (-1)
    rw [mixed_signs_code201]
    decide
  · exact Or.inr rfl

theorem mixed_row_code201_index007 :
    MixedNaturalRow directData (201 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 201 7 2493 (37,14) 1
  · change directData.mixedMaps[201]!.pairNumbers[7]! = 2493
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,14) 1 0 8 12 201
      masks037 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[7]! = 1
    rw [mixed_signs_code201]
    decide
  · exact Or.inl rfl

theorem mixed_row_code201_index008 :
    MixedNaturalRow directData (201 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 201 8 2625 (39,12) 1
  · change directData.mixedMaps[201]!.pairNumbers[8]! = 2625
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,12) 9 8 0 4 201
      masks039 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[8]! = 1
    rw [mixed_signs_code201]
    decide
  · exact Or.inl rfl

theorem mixed_row_code201_index009 :
    MixedNaturalRow directData (201 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 201 9 2561 (38,15) (-1)
  · change directData.mixedMaps[201]!.pairNumbers[9]! = 2561
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,15) 9 0 0 12 201
      masks038 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[9]! = (-1)
    rw [mixed_signs_code201]
    decide
  · exact Or.inr rfl

theorem mixed_row_code201_index010 :
    MixedNaturalRow directData (201 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 201 10 2693 (40,13) (-1)
  · change directData.mixedMaps[201]!.pairNumbers[10]! = 2693
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,13) 1 8 8 4 201
      masks040 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[10]! = (-1)
    rw [mixed_signs_code201]
    decide
  · exact Or.inr rfl

theorem mixed_row_code201_index011 :
    MixedNaturalRow directData (201 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 201 11 2883 (43,2) 1
  · change directData.mixedMaps[201]!.pairNumbers[11]! = 2883
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,2) 1 4 8 8 201
      masks043 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[11]! = 1
    rw [mixed_signs_code201]
    decide
  · exact Or.inl rfl

theorem mixed_row_code201_index012 :
    MixedNaturalRow directData (201 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 201 12 2820 (42,6) (-1)
  · change directData.mixedMaps[201]!.pairNumbers[12]! = 2820
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,6) 5 4 12 8 201
      masks042 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[12]! = (-1)
    rw [mixed_signs_code201]
    decide
  · exact Or.inr rfl

theorem mixed_row_code201_index013 :
    MixedNaturalRow directData (201 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 201 13 2757 (41,10) (-1)
  · change directData.mixedMaps[201]!.pairNumbers[13]! = 2757
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,10) 5 0 12 12 201
      masks041 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[13]! = (-1)
    rw [mixed_signs_code201]
    decide
  · exact Or.inr rfl

theorem mixed_row_code201_index014 :
    MixedNaturalRow directData (201 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 201 14 3346 (49,63) 1
  · change directData.mixedMaps[201]!.pairNumbers[14]! = 3346
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,63) 9 9 0 5 201
      masks049 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[14]! = 1
    rw [mixed_signs_code201]
    decide
  · exact Or.inl rfl

theorem mixed_row_code201_index015 :
    MixedNaturalRow directData (201 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 201 15 3610 (53,59) 1
  · change directData.mixedMaps[201]!.pairNumbers[15]! = 3610
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,59) 1 5 8 9 201
      masks053 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[15]! = 1
    rw [mixed_signs_code201]
    decide
  · exact Or.inl rfl

theorem mixed_row_code201_index016 :
    MixedNaturalRow directData (201 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 201 16 4006 (59,53) 1
  · change directData.mixedMaps[201]!.pairNumbers[16]! = 4006
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,53) 8 9 1 5 201
      masks059 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[16]! = 1
    rw [mixed_signs_code201]
    decide
  · exact Or.inl rfl

theorem mixed_row_code201_index017 :
    MixedNaturalRow directData (201 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 201 17 4270 (63,49) 1
  · change directData.mixedMaps[201]!.pairNumbers[17]! = 4270
    rw [mixed_numbers_code201]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,49) 0 5 9 9 201
      masks063 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[201]!.signs[17]! = 1
    rw [mixed_signs_code201]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code201 :
    ∀ i : Fin ((mixedCoordinates directData).gram 201).dimension,
      MixedRowSound directData (201 : Fin 256) i := by
  apply mixed_rows_of_natural directData 201 18 mixed_dimension_code201
  intro j
  fin_cases j
  · exact mixed_row_code201_index000
  · exact mixed_row_code201_index001
  · exact mixed_row_code201_index002
  · exact mixed_row_code201_index003
  · exact mixed_row_code201_index004
  · exact mixed_row_code201_index005
  · exact mixed_row_code201_index006
  · exact mixed_row_code201_index007
  · exact mixed_row_code201_index008
  · exact mixed_row_code201_index009
  · exact mixed_row_code201_index010
  · exact mixed_row_code201_index011
  · exact mixed_row_code201_index012
  · exact mixed_row_code201_index013
  · exact mixed_row_code201_index014
  · exact mixed_row_code201_index015
  · exact mixed_row_code201_index016
  · exact mixed_row_code201_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
