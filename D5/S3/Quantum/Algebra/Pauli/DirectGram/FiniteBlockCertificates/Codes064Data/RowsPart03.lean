/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart03.holo_row_code069_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code069_index000 :
    HoloNaturalRow directData (69 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 69 0 42 (sortPair 0 42) 1
  · change directData.holoMaps[69]!.pairNumbers[0]! = 42
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 42 (sortPair 0 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 42) 0 0 5 4 69
      masks000 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[0]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index001 :
    HoloNaturalRow directData (69 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 69 1 537 (sortPair 8 37) 1
  · change directData.holoMaps[69]!.pairNumbers[1]! = 537
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 537 (sortPair 8 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 37) 4 4 1 0 69
      masks008 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[1]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index002 :
    HoloNaturalRow directData (69 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 69 2 596 (sortPair 9 38) 1
  · change directData.holoMaps[69]!.pairNumbers[2]! = 596
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 596 (sortPair 9 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 38) 12 4 9 0 69
      masks009 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[2]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index003 :
    HoloNaturalRow directData (69 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 69 3 654 (sortPair 10 39) 1
  · change directData.holoMaps[69]!.pairNumbers[3]! = 654
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 654 (sortPair 10 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 39) 12 12 9 8 69
      masks010 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[3]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index004 :
    HoloNaturalRow directData (69 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 69 4 711 (sortPair 11 40) 1
  · change directData.holoMaps[69]!.pairNumbers[4]! = 711
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 711 (sortPair 11 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 40) 4 12 1 8 69
      masks011 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[4]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index005 :
    HoloNaturalRow directData (69 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 69 5 1220 (sortPair 21 44) 1
  · change directData.holoMaps[69]!.pairNumbers[5]! = 1220
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 1220 (sortPair 21 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 44) 6 4 3 0 69
      masks021 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[5]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index006 :
    HoloNaturalRow directData (69 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 69 6 1515 (sortPair 28 45) 1
  · change directData.holoMaps[69]!.pairNumbers[6]! = 1515
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 1515 (sortPair 28 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 45) 6 6 3 2 69
      masks028 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[6]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index007 :
    HoloNaturalRow directData (69 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 69 7 1761 (sortPair 35 46) 1
  · change directData.holoMaps[69]!.pairNumbers[7]! = 1761
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 1761 (sortPair 35 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 46) 4 6 1 2 69
      masks035 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[7]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index008 :
    HoloNaturalRow directData (69 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 69 8 301 (sortPair 4 43) (-1)
  · change directData.holoMaps[69]!.pairNumbers[8]! = 301
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 301 (sortPair 4 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 43) 4 0 1 4 69
      masks004 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[8]! = (-1)
    rw [holo_signs_code069]
    decide
  · exact Or.inr rfl

theorem holo_row_code069_index009 :
    HoloNaturalRow directData (69 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 69 9 767 (sortPair 12 41) (-1)
  · change directData.holoMaps[69]!.pairNumbers[9]! = 767
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 767 (sortPair 12 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 41) 0 4 5 0 69
      masks012 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[9]! = (-1)
    rw [holo_signs_code069]
    decide
  · exact Or.inr rfl

theorem holo_row_code069_index010 :
    HoloNaturalRow directData (69 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 69 10 2083 (sortPair 47 62) 1
  · change directData.holoMaps[69]!.pairNumbers[10]! = 2083
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 2083 (sortPair 47 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 62) 1 1 4 5 69
      masks047 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[10]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index011 :
    HoloNaturalRow directData (69 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 69 11 2163 (sortPair 52 57) 1
  · change directData.holoMaps[69]!.pairNumbers[11]! = 2163
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 2163 (sortPair 52 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 57) 5 5 0 1 69
      masks052 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[11]! = 1
    rw [holo_signs_code069]
    decide
  · exact Or.inl rfl

theorem holo_row_code069_index012 :
    HoloNaturalRow directData (69 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 69 12 2154 (sortPair 51 63) (-1)
  · change directData.holoMaps[69]!.pairNumbers[12]! = 2154
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 2154 (sortPair 51 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 63) 5 1 0 5 69
      masks051 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[12]! = (-1)
    rw [holo_signs_code069]
    decide
  · exact Or.inr rfl

theorem holo_row_code069_index013 :
    HoloNaturalRow directData (69 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 69 13 2181 (sortPair 53 61) (-1)
  · change directData.holoMaps[69]!.pairNumbers[13]! = 2181
    rw [holo_numbers_code069]
    decide
  · exact row_decode_of_list_query directData 2181 (sortPair 53 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 61) 1 5 4 1 69
      masks053 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[69]!.signs[13]! = (-1)
    rw [holo_signs_code069]
    decide
  · exact Or.inr rfl

theorem holo_rows_code069 :
    ∀ i : Fin ((holoCoordinates directData).gram 69).dimension,
      HoloRowSound directData (69 : Fin 256) i := by
  apply holo_rows_of_natural directData 69 14 holo_dimension_code069
  intro j
  fin_cases j
  · exact holo_row_code069_index000
  · exact holo_row_code069_index001
  · exact holo_row_code069_index002
  · exact holo_row_code069_index003
  · exact holo_row_code069_index004
  · exact holo_row_code069_index005
  · exact holo_row_code069_index006
  · exact holo_row_code069_index007
  · exact holo_row_code069_index008
  · exact holo_row_code069_index009
  · exact holo_row_code069_index010
  · exact holo_row_code069_index011
  · exact holo_row_code069_index012
  · exact holo_row_code069_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code069_index000 :
    MixedNaturalRow directData (69 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 69 0 42 (0,42) 1
  · change directData.mixedMaps[69]!.pairNumbers[0]! = 42
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,42) 0 0 5 4 69
      masks000 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[0]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index001 :
    MixedNaturalRow directData (69 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 69 1 573 (8,37) 1
  · change directData.mixedMaps[69]!.pairNumbers[1]! = 573
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,37) 4 4 1 0 69
      masks008 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[1]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index002 :
    MixedNaturalRow directData (69 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 69 2 641 (9,38) 1
  · change directData.mixedMaps[69]!.pairNumbers[2]! = 641
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,38) 12 4 9 0 69
      masks009 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[2]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index003 :
    MixedNaturalRow directData (69 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 69 3 709 (10,39) 1
  · change directData.mixedMaps[69]!.pairNumbers[3]! = 709
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,39) 12 12 9 8 69
      masks010 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[3]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index004 :
    MixedNaturalRow directData (69 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 69 4 777 (11,40) 1
  · change directData.mixedMaps[69]!.pairNumbers[4]! = 777
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,40) 4 12 1 8 69
      masks011 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[4]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index005 :
    MixedNaturalRow directData (69 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 69 5 1451 (21,44) 1
  · change directData.mixedMaps[69]!.pairNumbers[5]! = 1451
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,44) 6 4 3 0 69
      masks021 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[5]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index006 :
    MixedNaturalRow directData (69 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 69 6 1921 (28,45) 1
  · change directData.mixedMaps[69]!.pairNumbers[6]! = 1921
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,45) 6 6 3 2 69
      masks028 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[6]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index007 :
    MixedNaturalRow directData (69 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 69 7 2391 (35,46) 1
  · change directData.mixedMaps[69]!.pairNumbers[7]! = 2391
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,46) 4 6 1 2 69
      masks035 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[7]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index008 :
    MixedNaturalRow directData (69 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 69 8 311 (4,43) (-1)
  · change directData.mixedMaps[69]!.pairNumbers[8]! = 311
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,43) 4 0 1 4 69
      masks004 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[8]! = (-1)
    rw [mixed_signs_code069]
    decide
  · exact Or.inr rfl

theorem mixed_row_code069_index009 :
    MixedNaturalRow directData (69 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 69 9 845 (12,41) (-1)
  · change directData.mixedMaps[69]!.pairNumbers[9]! = 845
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,41) 0 4 5 0 69
      masks012 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[9]! = (-1)
    rw [mixed_signs_code069]
    decide
  · exact Or.inr rfl

theorem mixed_row_code069_index010 :
    MixedNaturalRow directData (69 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 69 10 2487 (37,8) 1
  · change directData.mixedMaps[69]!.pairNumbers[10]! = 2487
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,8) 1 0 4 4 69
      masks037 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[10]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index011 :
    MixedNaturalRow directData (69 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 69 11 2555 (38,9) 1
  · change directData.mixedMaps[69]!.pairNumbers[11]! = 2555
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,9) 9 0 12 4 69
      masks038 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[11]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index012 :
    MixedNaturalRow directData (69 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 69 12 2623 (39,10) 1
  · change directData.mixedMaps[69]!.pairNumbers[12]! = 2623
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,10) 9 8 12 12 69
      masks039 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[12]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index013 :
    MixedNaturalRow directData (69 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 69 13 2691 (40,11) 1
  · change directData.mixedMaps[69]!.pairNumbers[13]! = 2691
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,11) 1 8 4 12 69
      masks040 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[13]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index014 :
    MixedNaturalRow directData (69 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 69 14 2969 (44,21) 1
  · change directData.mixedMaps[69]!.pairNumbers[14]! = 2969
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,21) 3 0 6 4 69
      masks044 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[14]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index015 :
    MixedNaturalRow directData (69 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 69 15 3043 (45,28) 1
  · change directData.mixedMaps[69]!.pairNumbers[15]! = 3043
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,28) 3 2 6 6 69
      masks045 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[15]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index016 :
    MixedNaturalRow directData (69 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 69 16 3117 (46,35) 1
  · change directData.mixedMaps[69]!.pairNumbers[16]! = 3117
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,35) 1 2 4 6 69
      masks046 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[16]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index017 :
    MixedNaturalRow directData (69 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 69 17 2814 (42,0) 1
  · change directData.mixedMaps[69]!.pairNumbers[17]! = 2814
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,0) 5 4 0 0 69
      masks042 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[17]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index018 :
    MixedNaturalRow directData (69 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 69 18 2759 (41,12) (-1)
  · change directData.mixedMaps[69]!.pairNumbers[18]! = 2759
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,12) 5 0 0 4 69
      masks041 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[18]! = (-1)
    rw [mixed_signs_code069]
    decide
  · exact Or.inr rfl

theorem mixed_row_code069_index019 :
    MixedNaturalRow directData (69 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 69 19 2885 (43,4) (-1)
  · change directData.mixedMaps[69]!.pairNumbers[19]! = 2885
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,4) 1 4 4 0 69
      masks043 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[19]! = (-1)
    rw [mixed_signs_code069]
    decide
  · exact Or.inr rfl

theorem mixed_row_code069_index020 :
    MixedNaturalRow directData (69 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 69 20 3211 (47,62) 1
  · change directData.mixedMaps[69]!.pairNumbers[20]! = 3211
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,62) 1 1 4 5 69
      masks047 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[20]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index021 :
    MixedNaturalRow directData (69 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 69 21 3541 (52,57) 1
  · change directData.mixedMaps[69]!.pairNumbers[21]! = 3541
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,57) 5 5 0 1 69
      masks052 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[21]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index022 :
    MixedNaturalRow directData (69 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 69 22 3480 (51,63) (-1)
  · change directData.mixedMaps[69]!.pairNumbers[22]! = 3480
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,63) 5 1 0 5 69
      masks051 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[22]! = (-1)
    rw [mixed_signs_code069]
    decide
  · exact Or.inr rfl

theorem mixed_row_code069_index023 :
    MixedNaturalRow directData (69 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 69 23 3612 (53,61) (-1)
  · change directData.mixedMaps[69]!.pairNumbers[23]! = 3612
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,61) 1 5 4 1 69
      masks053 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[23]! = (-1)
    rw [mixed_signs_code069]
    decide
  · exact Or.inr rfl

theorem mixed_row_code069_index024 :
    MixedNaturalRow directData (69 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 69 24 3871 (57,52) 1
  · change directData.mixedMaps[69]!.pairNumbers[24]! = 3871
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,52) 0 1 5 5 69
      masks057 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[24]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index025 :
    MixedNaturalRow directData (69 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 69 25 4201 (62,47) 1
  · change directData.mixedMaps[69]!.pairNumbers[25]! = 4201
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,47) 4 5 1 1 69
      masks062 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[25]! = 1
    rw [mixed_signs_code069]
    decide
  · exact Or.inl rfl

theorem mixed_row_code069_index026 :
    MixedNaturalRow directData (69 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 69 26 4140 (61,53) (-1)
  · change directData.mixedMaps[69]!.pairNumbers[26]! = 4140
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,53) 4 1 1 5 69
      masks061 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[26]! = (-1)
    rw [mixed_signs_code069]
    decide
  · exact Or.inr rfl

theorem mixed_row_code069_index027 :
    MixedNaturalRow directData (69 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 69 27 4272 (63,51) (-1)
  · change directData.mixedMaps[69]!.pairNumbers[27]! = 4272
    rw [mixed_numbers_code069]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,51) 0 5 5 1 69
      masks063 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[69]!.signs[27]! = (-1)
    rw [mixed_signs_code069]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code069 :
    ∀ i : Fin ((mixedCoordinates directData).gram 69).dimension,
      MixedRowSound directData (69 : Fin 256) i := by
  apply mixed_rows_of_natural directData 69 28 mixed_dimension_code069
  intro j
  fin_cases j
  · exact mixed_row_code069_index000
  · exact mixed_row_code069_index001
  · exact mixed_row_code069_index002
  · exact mixed_row_code069_index003
  · exact mixed_row_code069_index004
  · exact mixed_row_code069_index005
  · exact mixed_row_code069_index006
  · exact mixed_row_code069_index007
  · exact mixed_row_code069_index008
  · exact mixed_row_code069_index009
  · exact mixed_row_code069_index010
  · exact mixed_row_code069_index011
  · exact mixed_row_code069_index012
  · exact mixed_row_code069_index013
  · exact mixed_row_code069_index014
  · exact mixed_row_code069_index015
  · exact mixed_row_code069_index016
  · exact mixed_row_code069_index017
  · exact mixed_row_code069_index018
  · exact mixed_row_code069_index019
  · exact mixed_row_code069_index020
  · exact mixed_row_code069_index021
  · exact mixed_row_code069_index022
  · exact mixed_row_code069_index023
  · exact mixed_row_code069_index024
  · exact mixed_row_code069_index025
  · exact mixed_row_code069_index026
  · exact mixed_row_code069_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
