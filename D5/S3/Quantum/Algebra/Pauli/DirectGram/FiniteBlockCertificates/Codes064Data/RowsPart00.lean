/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart00.holo_row_code065_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code065_index000 :
    HoloNaturalRow directData (65 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 65 0 43 (sortPair 0 43) 1
  · change directData.holoMaps[65]!.pairNumbers[0]! = 43
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 43 (sortPair 0 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 43) 0 0 1 4 65
      masks000 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[0]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index001 :
    HoloNaturalRow directData (65 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 65 1 763 (sortPair 12 37) 1
  · change directData.holoMaps[65]!.pairNumbers[1]! = 763
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 763 (sortPair 12 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 37) 0 4 1 0 65
      masks012 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[1]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index002 :
    HoloNaturalRow directData (65 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 65 2 818 (sortPair 13 38) 1
  · change directData.holoMaps[65]!.pairNumbers[2]! = 818
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 818 (sortPair 13 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 38) 8 4 9 0 65
      masks013 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[2]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index003 :
    HoloNaturalRow directData (65 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 65 3 872 (sortPair 14 39) 1
  · change directData.holoMaps[65]!.pairNumbers[3]! = 872
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 872 (sortPair 14 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 39) 8 12 9 8 65
      masks014 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[3]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index004 :
    HoloNaturalRow directData (65 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 65 4 925 (sortPair 15 40) 1
  · change directData.holoMaps[65]!.pairNumbers[4]! = 925
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 925 (sortPair 15 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 40) 0 12 1 8 65
      masks015 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[4]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index005 :
    HoloNaturalRow directData (65 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 65 5 1265 (sortPair 22 44) 1
  · change directData.holoMaps[65]!.pairNumbers[5]! = 1265
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 1265 (sortPair 22 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 44) 2 4 3 0 65
      masks022 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[5]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index006 :
    HoloNaturalRow directData (65 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 65 6 1553 (sortPair 29 45) 1
  · change directData.holoMaps[65]!.pairNumbers[6]! = 1553
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 1553 (sortPair 29 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 45) 2 6 3 2 65
      masks029 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[6]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index007 :
    HoloNaturalRow directData (65 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 65 7 1792 (sortPair 36 46) 1
  · change directData.holoMaps[65]!.pairNumbers[7]! = 1792
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 1792 (sortPair 36 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 46) 0 6 1 2 65
      masks036 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[7]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index008 :
    HoloNaturalRow directData (65 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 65 8 541 (sortPair 8 41) (-1)
  · change directData.holoMaps[65]!.pairNumbers[8]! = 541
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 541 (sortPair 8 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 41) 4 4 5 0 65
      masks008 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[8]! = (-1)
    rw [holo_signs_code065]
    decide
  · exact Or.inr rfl

theorem holo_row_code065_index009 :
    HoloNaturalRow directData (65 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 65 9 300 (sortPair 4 42) (-1)
  · change directData.holoMaps[65]!.pairNumbers[9]! = 300
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 300 (sortPair 4 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 42) 4 0 5 4 65
      masks004 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[9]! = (-1)
    rw [holo_signs_code065]
    decide
  · exact Or.inr rfl

theorem holo_row_code065_index010 :
    HoloNaturalRow directData (65 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 65 10 2084 (sortPair 47 63) 1
  · change directData.holoMaps[65]!.pairNumbers[10]! = 2084
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 2084 (sortPair 47 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 63) 1 1 0 5 65
      masks047 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[10]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index011 :
    HoloNaturalRow directData (65 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 65 11 2177 (sortPair 53 57) 1
  · change directData.holoMaps[65]!.pairNumbers[11]! = 2177
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 2177 (sortPair 53 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 57) 1 5 0 1 65
      masks053 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[11]! = 1
    rw [holo_signs_code065]
    decide
  · exact Or.inl rfl

theorem holo_row_code065_index012 :
    HoloNaturalRow directData (65 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 65 12 2167 (sortPair 52 61) (-1)
  · change directData.holoMaps[65]!.pairNumbers[12]! = 2167
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 2167 (sortPair 52 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 61) 5 5 4 1 65
      masks052 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[12]! = (-1)
    rw [holo_signs_code065]
    decide
  · exact Or.inr rfl

theorem holo_row_code065_index013 :
    HoloNaturalRow directData (65 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 65 13 2153 (sortPair 51 62) (-1)
  · change directData.holoMaps[65]!.pairNumbers[13]! = 2153
    rw [holo_numbers_code065]
    decide
  · exact row_decode_of_list_query directData 2153 (sortPair 51 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 62) 5 1 4 5 65
      masks051 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[65]!.signs[13]! = (-1)
    rw [holo_signs_code065]
    decide
  · exact Or.inr rfl

theorem holo_rows_code065 :
    ∀ i : Fin ((holoCoordinates directData).gram 65).dimension,
      HoloRowSound directData (65 : Fin 256) i := by
  apply holo_rows_of_natural directData 65 14 holo_dimension_code065
  intro j
  fin_cases j
  · exact holo_row_code065_index000
  · exact holo_row_code065_index001
  · exact holo_row_code065_index002
  · exact holo_row_code065_index003
  · exact holo_row_code065_index004
  · exact holo_row_code065_index005
  · exact holo_row_code065_index006
  · exact holo_row_code065_index007
  · exact holo_row_code065_index008
  · exact holo_row_code065_index009
  · exact holo_row_code065_index010
  · exact holo_row_code065_index011
  · exact holo_row_code065_index012
  · exact holo_row_code065_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code065_index000 :
    MixedNaturalRow directData (65 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 65 0 43 (0,43) 1
  · change directData.mixedMaps[65]!.pairNumbers[0]! = 43
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,43) 0 0 1 4 65
      masks000 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[0]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index001 :
    MixedNaturalRow directData (65 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 65 1 841 (12,37) 1
  · change directData.mixedMaps[65]!.pairNumbers[1]! = 841
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,37) 0 4 1 0 65
      masks012 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[1]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index002 :
    MixedNaturalRow directData (65 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 65 2 909 (13,38) 1
  · change directData.mixedMaps[65]!.pairNumbers[2]! = 909
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,38) 8 4 9 0 65
      masks013 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[2]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index003 :
    MixedNaturalRow directData (65 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 65 3 977 (14,39) 1
  · change directData.mixedMaps[65]!.pairNumbers[3]! = 977
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,39) 8 12 9 8 65
      masks014 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[3]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index004 :
    MixedNaturalRow directData (65 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 65 4 1045 (15,40) 1
  · change directData.mixedMaps[65]!.pairNumbers[4]! = 1045
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,40) 0 12 1 8 65
      masks015 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[4]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index005 :
    MixedNaturalRow directData (65 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 65 5 1518 (22,44) 1
  · change directData.mixedMaps[65]!.pairNumbers[5]! = 1518
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,44) 2 4 3 0 65
      masks022 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[5]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index006 :
    MixedNaturalRow directData (65 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 65 6 1988 (29,45) 1
  · change directData.mixedMaps[65]!.pairNumbers[6]! = 1988
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,45) 2 6 3 2 65
      masks029 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[6]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index007 :
    MixedNaturalRow directData (65 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 65 7 2458 (36,46) 1
  · change directData.mixedMaps[65]!.pairNumbers[7]! = 2458
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,46) 0 6 1 2 65
      masks036 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[7]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index008 :
    MixedNaturalRow directData (65 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 65 8 577 (8,41) (-1)
  · change directData.mixedMaps[65]!.pairNumbers[8]! = 577
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,41) 4 4 5 0 65
      masks008 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[8]! = (-1)
    rw [mixed_signs_code065]
    decide
  · exact Or.inr rfl

theorem mixed_row_code065_index009 :
    MixedNaturalRow directData (65 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 65 9 310 (4,42) (-1)
  · change directData.mixedMaps[65]!.pairNumbers[9]! = 310
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,42) 4 0 5 4 65
      masks004 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[9]! = (-1)
    rw [mixed_signs_code065]
    decide
  · exact Or.inr rfl

theorem mixed_row_code065_index010 :
    MixedNaturalRow directData (65 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 65 10 2491 (37,12) 1
  · change directData.mixedMaps[65]!.pairNumbers[10]! = 2491
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,12) 1 0 0 4 65
      masks037 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[10]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index011 :
    MixedNaturalRow directData (65 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 65 11 2559 (38,13) 1
  · change directData.mixedMaps[65]!.pairNumbers[11]! = 2559
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,13) 9 0 8 4 65
      masks038 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[11]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index012 :
    MixedNaturalRow directData (65 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 65 12 2627 (39,14) 1
  · change directData.mixedMaps[65]!.pairNumbers[12]! = 2627
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,14) 9 8 8 12 65
      masks039 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[12]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index013 :
    MixedNaturalRow directData (65 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 65 13 2695 (40,15) 1
  · change directData.mixedMaps[65]!.pairNumbers[13]! = 2695
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,15) 1 8 0 12 65
      masks040 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[13]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index014 :
    MixedNaturalRow directData (65 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 65 14 2970 (44,22) 1
  · change directData.mixedMaps[65]!.pairNumbers[14]! = 2970
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,22) 3 0 2 4 65
      masks044 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[14]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index015 :
    MixedNaturalRow directData (65 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 65 15 3044 (45,29) 1
  · change directData.mixedMaps[65]!.pairNumbers[15]! = 3044
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,29) 3 2 2 6 65
      masks045 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[15]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index016 :
    MixedNaturalRow directData (65 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 65 16 3118 (46,36) 1
  · change directData.mixedMaps[65]!.pairNumbers[16]! = 3118
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,36) 1 2 0 6 65
      masks046 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[16]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index017 :
    MixedNaturalRow directData (65 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 65 17 2881 (43,0) 1
  · change directData.mixedMaps[65]!.pairNumbers[17]! = 2881
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,0) 1 4 0 0 65
      masks043 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[17]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index018 :
    MixedNaturalRow directData (65 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 65 18 2818 (42,4) (-1)
  · change directData.mixedMaps[65]!.pairNumbers[18]! = 2818
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,4) 5 4 4 0 65
      masks042 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[18]! = (-1)
    rw [mixed_signs_code065]
    decide
  · exact Or.inr rfl

theorem mixed_row_code065_index019 :
    MixedNaturalRow directData (65 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 65 19 2755 (41,8) (-1)
  · change directData.mixedMaps[65]!.pairNumbers[19]! = 2755
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,8) 5 0 4 4 65
      masks041 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[19]! = (-1)
    rw [mixed_signs_code065]
    decide
  · exact Or.inr rfl

theorem mixed_row_code065_index020 :
    MixedNaturalRow directData (65 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 65 20 3212 (47,63) 1
  · change directData.mixedMaps[65]!.pairNumbers[20]! = 3212
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,63) 1 1 0 5 65
      masks047 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[20]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index021 :
    MixedNaturalRow directData (65 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 65 21 3608 (53,57) 1
  · change directData.mixedMaps[65]!.pairNumbers[21]! = 3608
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,57) 1 5 0 1 65
      masks053 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[21]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index022 :
    MixedNaturalRow directData (65 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 65 22 3545 (52,61) (-1)
  · change directData.mixedMaps[65]!.pairNumbers[22]! = 3545
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,61) 5 5 4 1 65
      masks052 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[22]! = (-1)
    rw [mixed_signs_code065]
    decide
  · exact Or.inr rfl

theorem mixed_row_code065_index023 :
    MixedNaturalRow directData (65 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 65 23 3479 (51,62) (-1)
  · change directData.mixedMaps[65]!.pairNumbers[23]! = 3479
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,62) 5 1 4 5 65
      masks051 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[23]! = (-1)
    rw [mixed_signs_code065]
    decide
  · exact Or.inr rfl

theorem mixed_row_code065_index024 :
    MixedNaturalRow directData (65 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 65 24 3872 (57,53) 1
  · change directData.mixedMaps[65]!.pairNumbers[24]! = 3872
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,53) 0 1 1 5 65
      masks057 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[24]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index025 :
    MixedNaturalRow directData (65 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 65 25 4268 (63,47) 1
  · change directData.mixedMaps[65]!.pairNumbers[25]! = 4268
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,47) 0 5 1 1 65
      masks063 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[25]! = 1
    rw [mixed_signs_code065]
    decide
  · exact Or.inl rfl

theorem mixed_row_code065_index026 :
    MixedNaturalRow directData (65 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 65 26 4205 (62,51) (-1)
  · change directData.mixedMaps[65]!.pairNumbers[26]! = 4205
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,51) 4 5 5 1 65
      masks062 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[26]! = (-1)
    rw [mixed_signs_code065]
    decide
  · exact Or.inr rfl

theorem mixed_row_code065_index027 :
    MixedNaturalRow directData (65 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 65 27 4139 (61,52) (-1)
  · change directData.mixedMaps[65]!.pairNumbers[27]! = 4139
    rw [mixed_numbers_code065]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,52) 4 1 5 5 65
      masks061 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[65]!.signs[27]! = (-1)
    rw [mixed_signs_code065]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code065 :
    ∀ i : Fin ((mixedCoordinates directData).gram 65).dimension,
      MixedRowSound directData (65 : Fin 256) i := by
  apply mixed_rows_of_natural directData 65 28 mixed_dimension_code065
  intro j
  fin_cases j
  · exact mixed_row_code065_index000
  · exact mixed_row_code065_index001
  · exact mixed_row_code065_index002
  · exact mixed_row_code065_index003
  · exact mixed_row_code065_index004
  · exact mixed_row_code065_index005
  · exact mixed_row_code065_index006
  · exact mixed_row_code065_index007
  · exact mixed_row_code065_index008
  · exact mixed_row_code065_index009
  · exact mixed_row_code065_index010
  · exact mixed_row_code065_index011
  · exact mixed_row_code065_index012
  · exact mixed_row_code065_index013
  · exact mixed_row_code065_index014
  · exact mixed_row_code065_index015
  · exact mixed_row_code065_index016
  · exact mixed_row_code065_index017
  · exact mixed_row_code065_index018
  · exact mixed_row_code065_index019
  · exact mixed_row_code065_index020
  · exact mixed_row_code065_index021
  · exact mixed_row_code065_index022
  · exact mixed_row_code065_index023
  · exact mixed_row_code065_index024
  · exact mixed_row_code065_index025
  · exact mixed_row_code065_index026
  · exact mixed_row_code065_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
