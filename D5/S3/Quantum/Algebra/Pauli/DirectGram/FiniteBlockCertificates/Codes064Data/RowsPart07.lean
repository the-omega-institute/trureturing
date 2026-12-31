/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart07.holo_row_code073_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code073_index000 :
    HoloNaturalRow directData (73 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 73 0 109 (sortPair 1 43) 1
  · change directData.holoMaps[73]!.pairNumbers[0]! = 109
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 109 (sortPair 1 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 43) 8 0 1 4 73
      masks001 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[0]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_row_code073_index001 :
    HoloNaturalRow directData (73 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 73 1 764 (sortPair 12 38) 1
  · change directData.holoMaps[73]!.pairNumbers[1]! = 764
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 764 (sortPair 12 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 38) 0 4 9 0 73
      masks012 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[1]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_row_code073_index002 :
    HoloNaturalRow directData (73 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 73 2 817 (sortPair 13 37) 1
  · change directData.holoMaps[73]!.pairNumbers[2]! = 817
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 817 (sortPair 13 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 37) 8 4 1 0 73
      masks013 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[2]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_row_code073_index003 :
    HoloNaturalRow directData (73 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 73 3 873 (sortPair 14 40) 1
  · change directData.holoMaps[73]!.pairNumbers[3]! = 873
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 873 (sortPair 14 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 40) 8 12 1 8 73
      masks014 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[3]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_row_code073_index004 :
    HoloNaturalRow directData (73 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 73 4 924 (sortPair 15 39) 1
  · change directData.holoMaps[73]!.pairNumbers[4]! = 924
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 924 (sortPair 15 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 39) 0 12 9 8 73
      masks015 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[4]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_row_code073_index005 :
    HoloNaturalRow directData (73 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 73 5 599 (sortPair 9 41) (-1)
  · change directData.holoMaps[73]!.pairNumbers[5]! = 599
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 599 (sortPair 9 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 41) 12 4 5 0 73
      masks009 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[5]! = (-1)
    rw [holo_signs_code073]
    decide
  · exact Or.inr rfl

theorem holo_row_code073_index006 :
    HoloNaturalRow directData (73 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 73 6 362 (sortPair 5 42) (-1)
  · change directData.holoMaps[73]!.pairNumbers[6]! = 362
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 362 (sortPair 5 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 42) 12 0 5 4 73
      masks005 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[6]! = (-1)
    rw [holo_signs_code073]
    decide
  · exact Or.inr rfl

theorem holo_row_code073_index007 :
    HoloNaturalRow directData (73 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 73 7 2103 (sortPair 48 63) 1
  · change directData.holoMaps[73]!.pairNumbers[7]! = 2103
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 2103 (sortPair 48 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 63) 9 1 0 5 73
      masks048 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[7]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_row_code073_index008 :
    HoloNaturalRow directData (73 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 73 8 2178 (sortPair 53 58) 1
  · change directData.holoMaps[73]!.pairNumbers[8]! = 2178
    rw [holo_numbers_code073]
    decide
  · exact row_decode_of_list_query directData 2178 (sortPair 53 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 58) 1 5 8 1 73
      masks053 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[73]!.signs[8]! = 1
    rw [holo_signs_code073]
    decide
  · exact Or.inl rfl

theorem holo_rows_code073 :
    ∀ i : Fin ((holoCoordinates directData).gram 73).dimension,
      HoloRowSound directData (73 : Fin 256) i := by
  apply holo_rows_of_natural directData 73 9 holo_dimension_code073
  intro j
  fin_cases j
  · exact holo_row_code073_index000
  · exact holo_row_code073_index001
  · exact holo_row_code073_index002
  · exact holo_row_code073_index003
  · exact holo_row_code073_index004
  · exact holo_row_code073_index005
  · exact holo_row_code073_index006
  · exact holo_row_code073_index007
  · exact holo_row_code073_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code073_index000 :
    MixedNaturalRow directData (73 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 73 0 110 (1,43) 1
  · change directData.mixedMaps[73]!.pairNumbers[0]! = 110
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,43) 8 0 1 4 73
      masks001 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[0]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index001 :
    MixedNaturalRow directData (73 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 73 1 842 (12,38) 1
  · change directData.mixedMaps[73]!.pairNumbers[1]! = 842
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,38) 0 4 9 0 73
      masks012 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[1]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index002 :
    MixedNaturalRow directData (73 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 73 2 908 (13,37) 1
  · change directData.mixedMaps[73]!.pairNumbers[2]! = 908
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,37) 8 4 1 0 73
      masks013 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[2]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index003 :
    MixedNaturalRow directData (73 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 73 3 978 (14,40) 1
  · change directData.mixedMaps[73]!.pairNumbers[3]! = 978
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,40) 8 12 1 8 73
      masks014 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[3]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index004 :
    MixedNaturalRow directData (73 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 73 4 1044 (15,39) 1
  · change directData.mixedMaps[73]!.pairNumbers[4]! = 1044
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,39) 0 12 9 8 73
      masks015 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[4]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index005 :
    MixedNaturalRow directData (73 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 73 5 644 (9,41) (-1)
  · change directData.mixedMaps[73]!.pairNumbers[5]! = 644
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,41) 12 4 5 0 73
      masks009 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[5]! = (-1)
    rw [mixed_signs_code073]
    decide
  · exact Or.inr rfl

theorem mixed_row_code073_index006 :
    MixedNaturalRow directData (73 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 73 6 377 (5,42) (-1)
  · change directData.mixedMaps[73]!.pairNumbers[6]! = 377
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,42) 12 0 5 4 73
      masks005 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[6]! = (-1)
    rw [mixed_signs_code073]
    decide
  · exact Or.inr rfl

theorem mixed_row_code073_index007 :
    MixedNaturalRow directData (73 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 73 7 2492 (37,13) 1
  · change directData.mixedMaps[73]!.pairNumbers[7]! = 2492
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,13) 1 0 8 4 73
      masks037 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[7]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index008 :
    MixedNaturalRow directData (73 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 73 8 2558 (38,12) 1
  · change directData.mixedMaps[73]!.pairNumbers[8]! = 2558
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,12) 9 0 0 4 73
      masks038 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[8]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index009 :
    MixedNaturalRow directData (73 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 73 9 2628 (39,15) 1
  · change directData.mixedMaps[73]!.pairNumbers[9]! = 2628
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,15) 9 8 0 12 73
      masks039 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[9]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index010 :
    MixedNaturalRow directData (73 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 73 10 2694 (40,14) 1
  · change directData.mixedMaps[73]!.pairNumbers[10]! = 2694
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,14) 1 8 8 12 73
      masks040 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[10]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index011 :
    MixedNaturalRow directData (73 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 73 11 2882 (43,1) 1
  · change directData.mixedMaps[73]!.pairNumbers[11]! = 2882
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,1) 1 4 8 0 73
      masks043 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[11]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index012 :
    MixedNaturalRow directData (73 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 73 12 2819 (42,5) (-1)
  · change directData.mixedMaps[73]!.pairNumbers[12]! = 2819
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,5) 5 4 12 0 73
      masks042 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[12]! = (-1)
    rw [mixed_signs_code073]
    decide
  · exact Or.inr rfl

theorem mixed_row_code073_index013 :
    MixedNaturalRow directData (73 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 73 13 2756 (41,9) (-1)
  · change directData.mixedMaps[73]!.pairNumbers[13]! = 2756
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,9) 5 0 12 4 73
      masks041 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[13]! = (-1)
    rw [mixed_signs_code073]
    decide
  · exact Or.inr rfl

theorem mixed_row_code073_index014 :
    MixedNaturalRow directData (73 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 73 14 3279 (48,63) 1
  · change directData.mixedMaps[73]!.pairNumbers[14]! = 3279
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,63) 9 1 0 5 73
      masks048 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[14]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index015 :
    MixedNaturalRow directData (73 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 73 15 3609 (53,58) 1
  · change directData.mixedMaps[73]!.pairNumbers[15]! = 3609
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,58) 1 5 8 1 73
      masks053 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[15]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index016 :
    MixedNaturalRow directData (73 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 73 16 3939 (58,53) 1
  · change directData.mixedMaps[73]!.pairNumbers[16]! = 3939
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,53) 8 1 1 5 73
      masks058 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[16]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_row_code073_index017 :
    MixedNaturalRow directData (73 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 73 17 4269 (63,48) 1
  · change directData.mixedMaps[73]!.pairNumbers[17]! = 4269
    rw [mixed_numbers_code073]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,48) 0 5 9 1 73
      masks063 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[73]!.signs[17]! = 1
    rw [mixed_signs_code073]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code073 :
    ∀ i : Fin ((mixedCoordinates directData).gram 73).dimension,
      MixedRowSound directData (73 : Fin 256) i := by
  apply mixed_rows_of_natural directData 73 18 mixed_dimension_code073
  intro j
  fin_cases j
  · exact mixed_row_code073_index000
  · exact mixed_row_code073_index001
  · exact mixed_row_code073_index002
  · exact mixed_row_code073_index003
  · exact mixed_row_code073_index004
  · exact mixed_row_code073_index005
  · exact mixed_row_code073_index006
  · exact mixed_row_code073_index007
  · exact mixed_row_code073_index008
  · exact mixed_row_code073_index009
  · exact mixed_row_code073_index010
  · exact mixed_row_code073_index011
  · exact mixed_row_code073_index012
  · exact mixed_row_code073_index013
  · exact mixed_row_code073_index014
  · exact mixed_row_code073_index015
  · exact mixed_row_code073_index016
  · exact mixed_row_code073_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
