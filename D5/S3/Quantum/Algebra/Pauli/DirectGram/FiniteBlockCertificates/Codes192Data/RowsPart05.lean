/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart05.holo_row_code197_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code197_index000 :
    HoloNaturalRow directData (197 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 197 0 237 (sortPair 3 42) 1
  · change directData.holoMaps[197]!.pairNumbers[0]! = 237
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 237 (sortPair 3 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 42) 0 8 5 4 197
      masks003 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[0]! = 1
    rw [holo_signs_code197]
    decide
  · exact Or.inl rfl

theorem holo_row_code197_index001 :
    HoloNaturalRow directData (197 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 197 1 540 (sortPair 8 40) 1
  · change directData.holoMaps[197]!.pairNumbers[1]! = 540
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 540 (sortPair 8 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 40) 4 4 1 8 197
      masks008 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[1]! = 1
    rw [holo_signs_code197]
    decide
  · exact Or.inl rfl

theorem holo_row_code197_index002 :
    HoloNaturalRow directData (197 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 197 2 708 (sortPair 11 37) 1
  · change directData.holoMaps[197]!.pairNumbers[2]! = 708
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 708 (sortPair 11 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 37) 4 12 1 0 197
      masks011 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[2]! = 1
    rw [holo_signs_code197]
    decide
  · exact Or.inl rfl

theorem holo_row_code197_index003 :
    HoloNaturalRow directData (197 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 197 3 653 (sortPair 10 38) (-1)
  · change directData.holoMaps[197]!.pairNumbers[3]! = 653
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 653 (sortPair 10 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 38) 12 12 9 0 197
      masks010 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[3]! = (-1)
    rw [holo_signs_code197]
    decide
  · exact Or.inr rfl

theorem holo_row_code197_index004 :
    HoloNaturalRow directData (197 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 197 4 597 (sortPair 9 39) (-1)
  · change directData.holoMaps[197]!.pairNumbers[4]! = 597
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 597 (sortPair 9 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 39) 12 4 9 8 197
      masks009 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[4]! = (-1)
    rw [holo_signs_code197]
    decide
  · exact Or.inr rfl

theorem holo_row_code197_index005 :
    HoloNaturalRow directData (197 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 197 5 484 (sortPair 7 43) (-1)
  · change directData.holoMaps[197]!.pairNumbers[5]! = 484
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 484 (sortPair 7 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 43) 4 8 1 4 197
      masks007 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[5]! = (-1)
    rw [holo_signs_code197]
    decide
  · exact Or.inr rfl

theorem holo_row_code197_index006 :
    HoloNaturalRow directData (197 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 197 6 926 (sortPair 15 41) (-1)
  · change directData.holoMaps[197]!.pairNumbers[6]! = 926
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 926 (sortPair 15 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 41) 0 12 5 0 197
      masks015 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[6]! = (-1)
    rw [holo_signs_code197]
    decide
  · exact Or.inr rfl

theorem holo_row_code197_index007 :
    HoloNaturalRow directData (197 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 197 7 2137 (sortPair 50 62) 1
  · change directData.holoMaps[197]!.pairNumbers[7]! = 2137
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 2137 (sortPair 50 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 62) 1 9 4 5 197
      masks050 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[7]! = 1
    rw [holo_signs_code197]
    decide
  · exact Or.inl rfl

theorem holo_row_code197_index008 :
    HoloNaturalRow directData (197 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 197 8 2166 (sortPair 52 60) 1
  · change directData.holoMaps[197]!.pairNumbers[8]! = 2166
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 2166 (sortPair 52 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 60) 5 5 0 9 197
      masks052 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[8]! = 1
    rw [holo_signs_code197]
    decide
  · exact Or.inl rfl

theorem holo_rows_code197 :
    ∀ i : Fin ((holoCoordinates directData).gram 197).dimension,
      HoloRowSound directData (197 : Fin 256) i := by
  apply holo_rows_of_natural directData 197 9 holo_dimension_code197
  intro j
  fin_cases j
  · exact holo_row_code197_index000
  · exact holo_row_code197_index001
  · exact holo_row_code197_index002
  · exact holo_row_code197_index003
  · exact holo_row_code197_index004
  · exact holo_row_code197_index005
  · exact holo_row_code197_index006
  · exact holo_row_code197_index007
  · exact holo_row_code197_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code197_index000 :
    MixedNaturalRow directData (197 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 197 0 243 (3,42) 1
  · change directData.mixedMaps[197]!.pairNumbers[0]! = 243
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,42) 0 8 5 4 197
      masks003 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[0]! = 1
    rw [mixed_signs_code197]
    decide
  · exact Or.inl rfl

theorem mixed_row_code197_index001 :
    MixedNaturalRow directData (197 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 197 1 576 (8,40) 1
  · change directData.mixedMaps[197]!.pairNumbers[1]! = 576
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,40) 4 4 1 8 197
      masks008 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[1]! = 1
    rw [mixed_signs_code197]
    decide
  · exact Or.inl rfl

theorem mixed_row_code197_index002 :
    MixedNaturalRow directData (197 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 197 2 774 (11,37) 1
  · change directData.mixedMaps[197]!.pairNumbers[2]! = 774
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,37) 4 12 1 0 197
      masks011 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[2]! = 1
    rw [mixed_signs_code197]
    decide
  · exact Or.inl rfl

theorem mixed_row_code197_index003 :
    MixedNaturalRow directData (197 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 197 3 708 (10,38) (-1)
  · change directData.mixedMaps[197]!.pairNumbers[3]! = 708
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,38) 12 12 9 0 197
      masks010 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[3]! = (-1)
    rw [mixed_signs_code197]
    decide
  · exact Or.inr rfl

theorem mixed_row_code197_index004 :
    MixedNaturalRow directData (197 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 197 4 642 (9,39) (-1)
  · change directData.mixedMaps[197]!.pairNumbers[4]! = 642
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,39) 12 4 9 8 197
      masks009 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[4]! = (-1)
    rw [mixed_signs_code197]
    decide
  · exact Or.inr rfl

theorem mixed_row_code197_index005 :
    MixedNaturalRow directData (197 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 197 5 512 (7,43) (-1)
  · change directData.mixedMaps[197]!.pairNumbers[5]! = 512
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,43) 4 8 1 4 197
      masks007 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[5]! = (-1)
    rw [mixed_signs_code197]
    decide
  · exact Or.inr rfl

theorem mixed_row_code197_index006 :
    MixedNaturalRow directData (197 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 197 6 1046 (15,41) (-1)
  · change directData.mixedMaps[197]!.pairNumbers[6]! = 1046
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,41) 0 12 5 0 197
      masks015 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[6]! = (-1)
    rw [mixed_signs_code197]
    decide
  · exact Or.inr rfl

theorem mixed_row_code197_index007 :
    MixedNaturalRow directData (197 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 197 7 2490 (37,11) 1
  · change directData.mixedMaps[197]!.pairNumbers[7]! = 2490
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,11) 1 0 4 12 197
      masks037 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[7]! = 1
    rw [mixed_signs_code197]
    decide
  · exact Or.inl rfl

theorem mixed_row_code197_index008 :
    MixedNaturalRow directData (197 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 197 8 2688 (40,8) 1
  · change directData.mixedMaps[197]!.pairNumbers[8]! = 2688
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,8) 1 8 4 4 197
      masks040 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[8]! = 1
    rw [mixed_signs_code197]
    decide
  · exact Or.inl rfl

theorem mixed_row_code197_index009 :
    MixedNaturalRow directData (197 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 197 9 2622 (39,9) (-1)
  · change directData.mixedMaps[197]!.pairNumbers[9]! = 2622
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,9) 9 8 12 4 197
      masks039 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[9]! = (-1)
    rw [mixed_signs_code197]
    decide
  · exact Or.inr rfl

theorem mixed_row_code197_index010 :
    MixedNaturalRow directData (197 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 197 10 2556 (38,10) (-1)
  · change directData.mixedMaps[197]!.pairNumbers[10]! = 2556
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,10) 9 0 12 12 197
      masks038 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[10]! = (-1)
    rw [mixed_signs_code197]
    decide
  · exact Or.inr rfl

theorem mixed_row_code197_index011 :
    MixedNaturalRow directData (197 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 197 11 2817 (42,3) 1
  · change directData.mixedMaps[197]!.pairNumbers[11]! = 2817
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,3) 5 4 0 8 197
      masks042 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[11]! = 1
    rw [mixed_signs_code197]
    decide
  · exact Or.inl rfl

theorem mixed_row_code197_index012 :
    MixedNaturalRow directData (197 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 197 12 2762 (41,15) (-1)
  · change directData.mixedMaps[197]!.pairNumbers[12]! = 2762
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,15) 5 0 0 12 197
      masks041 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[12]! = (-1)
    rw [mixed_signs_code197]
    decide
  · exact Or.inr rfl

theorem mixed_row_code197_index013 :
    MixedNaturalRow directData (197 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 197 13 2888 (43,7) (-1)
  · change directData.mixedMaps[197]!.pairNumbers[13]! = 2888
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,7) 1 4 4 8 197
      masks043 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[13]! = (-1)
    rw [mixed_signs_code197]
    decide
  · exact Or.inr rfl

theorem mixed_row_code197_index014 :
    MixedNaturalRow directData (197 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 197 14 3412 (50,62) 1
  · change directData.mixedMaps[197]!.pairNumbers[14]! = 3412
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,62) 1 9 4 5 197
      masks050 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[14]! = 1
    rw [mixed_signs_code197]
    decide
  · exact Or.inl rfl

theorem mixed_row_code197_index015 :
    MixedNaturalRow directData (197 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 197 15 3544 (52,60) 1
  · change directData.mixedMaps[197]!.pairNumbers[15]! = 3544
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,60) 5 5 0 9 197
      masks052 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[15]! = 1
    rw [mixed_signs_code197]
    decide
  · exact Or.inl rfl

theorem mixed_row_code197_index016 :
    MixedNaturalRow directData (197 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 197 16 4072 (60,52) 1
  · change directData.mixedMaps[197]!.pairNumbers[16]! = 4072
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,52) 0 9 5 5 197
      masks060 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[16]! = 1
    rw [mixed_signs_code197]
    decide
  · exact Or.inl rfl

theorem mixed_row_code197_index017 :
    MixedNaturalRow directData (197 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 197 17 4204 (62,50) 1
  · change directData.mixedMaps[197]!.pairNumbers[17]! = 4204
    rw [mixed_numbers_code197]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,50) 4 5 1 9 197
      masks062 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[197]!.signs[17]! = 1
    rw [mixed_signs_code197]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code197 :
    ∀ i : Fin ((mixedCoordinates directData).gram 197).dimension,
      MixedRowSound directData (197 : Fin 256) i := by
  apply mixed_rows_of_natural directData 197 18 mixed_dimension_code197
  intro j
  fin_cases j
  · exact mixed_row_code197_index000
  · exact mixed_row_code197_index001
  · exact mixed_row_code197_index002
  · exact mixed_row_code197_index003
  · exact mixed_row_code197_index004
  · exact mixed_row_code197_index005
  · exact mixed_row_code197_index006
  · exact mixed_row_code197_index007
  · exact mixed_row_code197_index008
  · exact mixed_row_code197_index009
  · exact mixed_row_code197_index010
  · exact mixed_row_code197_index011
  · exact mixed_row_code197_index012
  · exact mixed_row_code197_index013
  · exact mixed_row_code197_index014
  · exact mixed_row_code197_index015
  · exact mixed_row_code197_index016
  · exact mixed_row_code197_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
