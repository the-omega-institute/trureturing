/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart10
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart10.holo_row_code028_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code028_index000 :
    HoloNaturalRow directData (28 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 28 0 127 (sortPair 1 61) 1
  · change directData.holoMaps[28]!.pairNumbers[0]! = 127
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 127 (sortPair 1 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 61) 8 0 4 1 28
      masks001 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[0]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index001 :
    HoloNaturalRow directData (28 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 28 1 316 (sortPair 4 58) 1
  · change directData.holoMaps[28]!.pairNumbers[1]! = 316
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 316 (sortPair 4 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 58) 4 0 8 1 28
      masks004 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[1]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index002 :
    HoloNaturalRow directData (28 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 28 2 377 (sortPair 5 57) 1
  · change directData.holoMaps[28]!.pairNumbers[2]! = 377
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 377 (sortPair 5 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 57) 12 0 0 1 28
      masks005 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[2]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index003 :
    HoloNaturalRow directData (28 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 28 3 441 (sortPair 6 60) 1
  · change directData.holoMaps[28]!.pairNumbers[3]! = 441
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 441 (sortPair 6 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 60) 12 8 0 9 28
      masks006 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[3]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index004 :
    HoloNaturalRow directData (28 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 28 4 500 (sortPair 7 59) 1
  · change directData.holoMaps[28]!.pairNumbers[4]! = 500
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 500 (sortPair 7 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 59) 4 8 8 9 28
      masks007 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[4]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index005 :
    HoloNaturalRow directData (28 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 28 5 621 (sortPair 9 63) 1
  · change directData.holoMaps[28]!.pairNumbers[5]! = 621
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 621 (sortPair 9 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 63) 12 4 0 5 28
      masks009 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[5]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index006 :
    HoloNaturalRow directData (28 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 28 6 842 (sortPair 13 62) 1
  · change directData.holoMaps[28]!.pairNumbers[6]! = 842
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 842 (sortPair 13 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 62) 8 4 4 5 28
      masks013 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[6]! = 1
    rw [holo_signs_code028]
    decide
  · exact Or.inl rfl

theorem holo_row_code028_index007 :
    HoloNaturalRow directData (28 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 28 7 1934 (sortPair 41 48) (-1)
  · change directData.holoMaps[28]!.pairNumbers[7]! = 1934
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 1934 (sortPair 41 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 48) 5 0 9 1 28
      masks041 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[7]! = (-1)
    rw [holo_signs_code028]
    decide
  · exact Or.inr rfl

theorem holo_row_code028_index008 :
    HoloNaturalRow directData (28 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 28 8 1856 (sortPair 38 51) (-1)
  · change directData.holoMaps[28]!.pairNumbers[8]! = 1856
    rw [holo_numbers_code028]
    decide
  · exact row_decode_of_list_query directData 1856 (sortPair 38 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 51) 9 0 5 1 28
      masks038 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[28]!.signs[8]! = (-1)
    rw [holo_signs_code028]
    decide
  · exact Or.inr rfl

theorem holo_rows_code028 :
    ∀ i : Fin ((holoCoordinates directData).gram 28).dimension,
      HoloRowSound directData (28 : Fin 256) i := by
  apply holo_rows_of_natural directData 28 9 holo_dimension_code028
  intro j
  fin_cases j
  · exact holo_row_code028_index000
  · exact holo_row_code028_index001
  · exact holo_row_code028_index002
  · exact holo_row_code028_index003
  · exact holo_row_code028_index004
  · exact holo_row_code028_index005
  · exact holo_row_code028_index006
  · exact holo_row_code028_index007
  · exact holo_row_code028_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code028_index000 :
    MixedNaturalRow directData (28 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 28 0 128 (1,61) 1
  · change directData.mixedMaps[28]!.pairNumbers[0]! = 128
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,61) 8 0 4 1 28
      masks001 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[0]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index001 :
    MixedNaturalRow directData (28 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 28 1 326 (4,58) 1
  · change directData.mixedMaps[28]!.pairNumbers[1]! = 326
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,58) 4 0 8 1 28
      masks004 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[1]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index002 :
    MixedNaturalRow directData (28 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 28 2 392 (5,57) 1
  · change directData.mixedMaps[28]!.pairNumbers[2]! = 392
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,57) 12 0 0 1 28
      masks005 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[2]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index003 :
    MixedNaturalRow directData (28 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 28 3 462 (6,60) 1
  · change directData.mixedMaps[28]!.pairNumbers[3]! = 462
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,60) 12 8 0 9 28
      masks006 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[3]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index004 :
    MixedNaturalRow directData (28 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 28 4 528 (7,59) 1
  · change directData.mixedMaps[28]!.pairNumbers[4]! = 528
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,59) 4 8 8 9 28
      masks007 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[4]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index005 :
    MixedNaturalRow directData (28 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 28 5 666 (9,63) 1
  · change directData.mixedMaps[28]!.pairNumbers[5]! = 666
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,63) 12 4 0 5 28
      masks009 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[5]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index006 :
    MixedNaturalRow directData (28 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 28 6 933 (13,62) 1
  · change directData.mixedMaps[28]!.pairNumbers[6]! = 933
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,62) 8 4 4 5 28
      masks013 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[6]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index007 :
    MixedNaturalRow directData (28 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 28 7 3824 (57,5) 1
  · change directData.mixedMaps[28]!.pairNumbers[7]! = 3824
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,5) 0 1 12 0 28
      masks057 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[7]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index008 :
    MixedNaturalRow directData (28 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 28 8 3890 (58,4) 1
  · change directData.mixedMaps[28]!.pairNumbers[8]! = 3890
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,4) 8 1 4 0 28
      masks058 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[8]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index009 :
    MixedNaturalRow directData (28 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 28 9 3960 (59,7) 1
  · change directData.mixedMaps[28]!.pairNumbers[9]! = 3960
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,7) 8 9 4 8 28
      masks059 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[9]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index010 :
    MixedNaturalRow directData (28 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 28 10 4026 (60,6) 1
  · change directData.mixedMaps[28]!.pairNumbers[10]! = 4026
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,6) 0 9 12 8 28
      masks060 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[10]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index011 :
    MixedNaturalRow directData (28 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 28 11 4088 (61,1) 1
  · change directData.mixedMaps[28]!.pairNumbers[11]! = 4088
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,1) 4 1 8 0 28
      masks061 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[11]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index012 :
    MixedNaturalRow directData (28 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 28 12 4167 (62,13) 1
  · change directData.mixedMaps[28]!.pairNumbers[12]! = 4167
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,13) 4 5 8 4 28
      masks062 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[12]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index013 :
    MixedNaturalRow directData (28 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 28 13 4230 (63,9) 1
  · change directData.mixedMaps[28]!.pairNumbers[13]! = 4230
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,9) 0 5 12 4 28
      masks063 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[13]! = 1
    rw [mixed_signs_code028]
    decide
  · exact Or.inl rfl

theorem mixed_row_code028_index014 :
    MixedNaturalRow directData (28 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 28 14 3257 (48,41) (-1)
  · change directData.mixedMaps[28]!.pairNumbers[14]! = 3257
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,41) 9 1 5 0 28
      masks048 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[14]! = (-1)
    rw [mixed_signs_code028]
    decide
  · exact Or.inr rfl

theorem mixed_row_code028_index015 :
    MixedNaturalRow directData (28 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 28 15 3455 (51,38) (-1)
  · change directData.mixedMaps[28]!.pairNumbers[15]! = 3455
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,38) 5 1 9 0 28
      masks051 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[15]! = (-1)
    rw [mixed_signs_code028]
    decide
  · exact Or.inr rfl

theorem mixed_row_code028_index016 :
    MixedNaturalRow directData (28 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 28 16 2597 (38,51) (-1)
  · change directData.mixedMaps[28]!.pairNumbers[16]! = 2597
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,51) 9 0 5 1 28
      masks038 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[16]! = (-1)
    rw [mixed_signs_code028]
    decide
  · exact Or.inr rfl

theorem mixed_row_code028_index017 :
    MixedNaturalRow directData (28 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 28 17 2795 (41,48) (-1)
  · change directData.mixedMaps[28]!.pairNumbers[17]! = 2795
    rw [mixed_numbers_code028]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,48) 5 0 9 1 28
      masks041 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[28]!.signs[17]! = (-1)
    rw [mixed_signs_code028]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code028 :
    ∀ i : Fin ((mixedCoordinates directData).gram 28).dimension,
      MixedRowSound directData (28 : Fin 256) i := by
  apply mixed_rows_of_natural directData 28 18 mixed_dimension_code028
  intro j
  fin_cases j
  · exact mixed_row_code028_index000
  · exact mixed_row_code028_index001
  · exact mixed_row_code028_index002
  · exact mixed_row_code028_index003
  · exact mixed_row_code028_index004
  · exact mixed_row_code028_index005
  · exact mixed_row_code028_index006
  · exact mixed_row_code028_index007
  · exact mixed_row_code028_index008
  · exact mixed_row_code028_index009
  · exact mixed_row_code028_index010
  · exact mixed_row_code028_index011
  · exact mixed_row_code028_index012
  · exact mixed_row_code028_index013
  · exact mixed_row_code028_index014
  · exact mixed_row_code028_index015
  · exact mixed_row_code028_index016
  · exact mixed_row_code028_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
