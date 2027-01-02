/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart02.holo_row_code036_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code036_index000 :
    HoloNaturalRow directData (36 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 36 0 34 (sortPair 0 34) 1
  · change directData.holoMaps[36]!.pairNumbers[0]! = 34
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 34 (sortPair 0 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 34) 0 0 4 2 36
      masks000 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[0]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index001 :
    HoloNaturalRow directData (36 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 36 1 288 (sortPair 4 30) 1
  · change directData.holoMaps[36]!.pairNumbers[1]! = 288
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 288 (sortPair 4 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 30) 4 0 0 2 36
      masks004 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[1]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index002 :
    HoloNaturalRow directData (36 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 36 2 351 (sortPair 5 31) 1
  · change directData.holoMaps[36]!.pairNumbers[2]! = 351
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 351 (sortPair 5 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 31) 12 0 8 2 36
      masks005 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[2]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index003 :
    HoloNaturalRow directData (36 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 36 3 413 (sortPair 6 32) 1
  · change directData.holoMaps[36]!.pairNumbers[3]! = 413
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 413 (sortPair 6 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 32) 12 8 8 10 36
      masks006 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[3]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index004 :
    HoloNaturalRow directData (36 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 36 4 474 (sortPair 7 33) 1
  · change directData.holoMaps[36]!.pairNumbers[4]! = 474
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 474 (sortPair 7 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 33) 4 8 0 10 36
      masks007 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[4]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index005 :
    HoloNaturalRow directData (36 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 36 5 1932 (sortPair 41 46) 1
  · change directData.holoMaps[36]!.pairNumbers[5]! = 1932
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 1932 (sortPair 41 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 46) 5 0 1 2 36
      masks041 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[5]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index006 :
    HoloNaturalRow directData (36 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 36 6 2147 (sortPair 51 56) 1
  · change directData.holoMaps[36]!.pairNumbers[6]! = 2147
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 2147 (sortPair 51 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 56) 5 1 1 3 36
      masks051 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[6]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index007 :
    HoloNaturalRow directData (36 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 36 7 2262 (sortPair 61 66) 1
  · change directData.holoMaps[36]!.pairNumbers[7]! = 2262
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 2262 (sortPair 61 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 61 66) 4 1 0 3 36
      masks061 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[7]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index008 :
    HoloNaturalRow directData (36 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 36 8 536 (sortPair 8 36) 1
  · change directData.holoMaps[36]!.pairNumbers[8]! = 536
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 536 (sortPair 8 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 36) 4 4 0 6 36
      masks008 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[8]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index009 :
    HoloNaturalRow directData (36 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 36 9 761 (sortPair 12 35) 1
  · change directData.holoMaps[36]!.pairNumbers[9]! = 761
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 761 (sortPair 12 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 35) 0 4 4 6 36
      masks012 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[9]! = 1
    rw [holo_signs_code036]
    decide
  · exact Or.inl rfl

theorem holo_row_code036_index010 :
    HoloNaturalRow directData (36 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 36 10 1153 (sortPair 20 23) (-1)
  · change directData.holoMaps[36]!.pairNumbers[10]! = 1153
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 1153 (sortPair 20 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 23) 6 0 2 2 36
      masks020 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[10]! = (-1)
    rw [holo_signs_code036]
    decide
  · exact Or.inr rfl

theorem holo_row_code036_index011 :
    HoloNaturalRow directData (36 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 36 11 963 (sortPair 16 27) (-1)
  · change directData.holoMaps[36]!.pairNumbers[11]! = 963
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 963 (sortPair 16 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 27) 2 0 6 2 36
      masks016 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[11]! = (-1)
    rw [holo_signs_code036]
    decide
  · exact Or.inr rfl

theorem holo_row_code036_index012 :
    HoloNaturalRow directData (36 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 36 12 1249 (sortPair 22 28) (-1)
  · change directData.holoMaps[36]!.pairNumbers[12]! = 1249
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 1249 (sortPair 22 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 28) 2 4 6 6 36
      masks022 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[12]! = (-1)
    rw [holo_signs_code036]
    decide
  · exact Or.inr rfl

theorem holo_row_code036_index013 :
    HoloNaturalRow directData (36 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 36 13 1205 (sortPair 21 29) (-1)
  · change directData.holoMaps[36]!.pairNumbers[13]! = 1205
    rw [holo_numbers_code036]
    decide
  · exact row_decode_of_list_query directData 1205 (sortPair 21 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 29) 6 4 2 6 36
      masks021 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[36]!.signs[13]! = (-1)
    rw [holo_signs_code036]
    decide
  · exact Or.inr rfl

theorem holo_rows_code036 :
    ∀ i : Fin ((holoCoordinates directData).gram 36).dimension,
      HoloRowSound directData (36 : Fin 256) i := by
  apply holo_rows_of_natural directData 36 14 holo_dimension_code036
  intro j
  fin_cases j
  · exact holo_row_code036_index000
  · exact holo_row_code036_index001
  · exact holo_row_code036_index002
  · exact holo_row_code036_index003
  · exact holo_row_code036_index004
  · exact holo_row_code036_index005
  · exact holo_row_code036_index006
  · exact holo_row_code036_index007
  · exact holo_row_code036_index008
  · exact holo_row_code036_index009
  · exact holo_row_code036_index010
  · exact holo_row_code036_index011
  · exact holo_row_code036_index012
  · exact holo_row_code036_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code036_index000 :
    MixedNaturalRow directData (36 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 36 0 34 (0,34) 1
  · change directData.mixedMaps[36]!.pairNumbers[0]! = 34
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,34) 0 0 4 2 36
      masks000 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[0]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index001 :
    MixedNaturalRow directData (36 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 36 1 298 (4,30) 1
  · change directData.mixedMaps[36]!.pairNumbers[1]! = 298
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,30) 4 0 0 2 36
      masks004 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[1]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index002 :
    MixedNaturalRow directData (36 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 36 2 366 (5,31) 1
  · change directData.mixedMaps[36]!.pairNumbers[2]! = 366
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,31) 12 0 8 2 36
      masks005 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[2]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index003 :
    MixedNaturalRow directData (36 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 36 3 434 (6,32) 1
  · change directData.mixedMaps[36]!.pairNumbers[3]! = 434
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,32) 12 8 8 10 36
      masks006 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[3]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index004 :
    MixedNaturalRow directData (36 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 36 4 502 (7,33) 1
  · change directData.mixedMaps[36]!.pairNumbers[4]! = 502
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,33) 4 8 0 10 36
      masks007 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[4]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index005 :
    MixedNaturalRow directData (36 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 36 5 2793 (41,46) 1
  · change directData.mixedMaps[36]!.pairNumbers[5]! = 2793
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,46) 5 0 1 2 36
      masks041 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[5]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index006 :
    MixedNaturalRow directData (36 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 36 6 3473 (51,56) 1
  · change directData.mixedMaps[36]!.pairNumbers[6]! = 3473
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,56) 5 1 1 3 36
      masks051 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[6]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index007 :
    MixedNaturalRow directData (36 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 36 7 4153 (61,66) 1
  · change directData.mixedMaps[36]!.pairNumbers[7]! = 4153
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,66) 4 1 0 3 36
      masks061 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[7]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index008 :
    MixedNaturalRow directData (36 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 36 8 572 (8,36) 1
  · change directData.mixedMaps[36]!.pairNumbers[8]! = 572
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,36) 4 4 0 6 36
      masks008 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[8]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index009 :
    MixedNaturalRow directData (36 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 36 9 839 (12,35) 1
  · change directData.mixedMaps[36]!.pairNumbers[9]! = 839
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,35) 0 4 4 6 36
      masks012 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[9]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index010 :
    MixedNaturalRow directData (36 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 36 10 2014 (30,4) 1
  · change directData.mixedMaps[36]!.pairNumbers[10]! = 2014
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,4) 0 2 4 0 36
      masks030 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[10]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index011 :
    MixedNaturalRow directData (36 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 36 11 2082 (31,5) 1
  · change directData.mixedMaps[36]!.pairNumbers[11]! = 2082
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,5) 8 2 12 0 36
      masks031 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[11]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index012 :
    MixedNaturalRow directData (36 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 36 12 2150 (32,6) 1
  · change directData.mixedMaps[36]!.pairNumbers[12]! = 2150
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,6) 8 10 12 8 36
      masks032 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[12]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index013 :
    MixedNaturalRow directData (36 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 36 13 2218 (33,7) 1
  · change directData.mixedMaps[36]!.pairNumbers[13]! = 2218
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,7) 0 10 4 8 36
      masks033 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[13]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index014 :
    MixedNaturalRow directData (36 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 36 14 3123 (46,41) 1
  · change directData.mixedMaps[36]!.pairNumbers[14]! = 3123
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,41) 1 2 5 0 36
      masks046 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[14]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index015 :
    MixedNaturalRow directData (36 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 36 15 3803 (56,51) 1
  · change directData.mixedMaps[36]!.pairNumbers[15]! = 3803
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,51) 1 3 5 1 36
      masks056 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[15]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index016 :
    MixedNaturalRow directData (36 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 36 16 4483 (66,61) 1
  · change directData.mixedMaps[36]!.pairNumbers[16]! = 4483
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,61) 0 3 4 1 36
      masks066 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[16]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index017 :
    MixedNaturalRow directData (36 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 36 17 2278 (34,0) 1
  · change directData.mixedMaps[36]!.pairNumbers[17]! = 2278
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,0) 4 2 0 0 36
      masks034 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[17]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index018 :
    MixedNaturalRow directData (36 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 36 18 2357 (35,12) 1
  · change directData.mixedMaps[36]!.pairNumbers[18]! = 2357
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,12) 4 6 0 4 36
      masks035 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[18]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index019 :
    MixedNaturalRow directData (36 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 36 19 2420 (36,8) 1
  · change directData.mixedMaps[36]!.pairNumbers[19]! = 2420
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,8) 0 6 4 4 36
      masks036 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[19]! = 1
    rw [mixed_signs_code036]
    decide
  · exact Or.inl rfl

theorem mixed_row_code036_index020 :
    MixedNaturalRow directData (36 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 36 20 1561 (23,20) (-1)
  · change directData.mixedMaps[36]!.pairNumbers[20]! = 1561
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,20) 2 2 6 0 36
      masks023 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[20]! = (-1)
    rw [mixed_signs_code036]
    decide
  · exact Or.inr rfl

theorem mixed_row_code036_index021 :
    MixedNaturalRow directData (36 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 36 21 1825 (27,16) (-1)
  · change directData.mixedMaps[36]!.pairNumbers[21]! = 1825
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,16) 6 2 2 0 36
      masks027 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[21]! = (-1)
    rw [mixed_signs_code036]
    decide
  · exact Or.inr rfl

theorem mixed_row_code036_index022 :
    MixedNaturalRow directData (36 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 36 22 1898 (28,22) (-1)
  · change directData.mixedMaps[36]!.pairNumbers[22]! = 1898
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,22) 6 6 2 4 36
      masks028 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[22]! = (-1)
    rw [mixed_signs_code036]
    decide
  · exact Or.inr rfl

theorem mixed_row_code036_index023 :
    MixedNaturalRow directData (36 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 36 23 1964 (29,21) (-1)
  · change directData.mixedMaps[36]!.pairNumbers[23]! = 1964
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,21) 2 6 6 4 36
      masks029 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[23]! = (-1)
    rw [mixed_signs_code036]
    decide
  · exact Or.inr rfl

theorem mixed_row_code036_index024 :
    MixedNaturalRow directData (36 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 36 24 1099 (16,27) (-1)
  · change directData.mixedMaps[36]!.pairNumbers[24]! = 1099
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,27) 2 0 6 2 36
      masks016 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[24]! = (-1)
    rw [mixed_signs_code036]
    decide
  · exact Or.inr rfl

theorem mixed_row_code036_index025 :
    MixedNaturalRow directData (36 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 36 25 1363 (20,23) (-1)
  · change directData.mixedMaps[36]!.pairNumbers[25]! = 1363
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,23) 6 0 2 2 36
      masks020 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[25]! = (-1)
    rw [mixed_signs_code036]
    decide
  · exact Or.inr rfl

theorem mixed_row_code036_index026 :
    MixedNaturalRow directData (36 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 36 26 1436 (21,29) (-1)
  · change directData.mixedMaps[36]!.pairNumbers[26]! = 1436
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,29) 6 4 2 6 36
      masks021 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[26]! = (-1)
    rw [mixed_signs_code036]
    decide
  · exact Or.inr rfl

theorem mixed_row_code036_index027 :
    MixedNaturalRow directData (36 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 36 27 1502 (22,28) (-1)
  · change directData.mixedMaps[36]!.pairNumbers[27]! = 1502
    rw [mixed_numbers_code036]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,28) 2 4 6 6 36
      masks022 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[36]!.signs[27]! = (-1)
    rw [mixed_signs_code036]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code036 :
    ∀ i : Fin ((mixedCoordinates directData).gram 36).dimension,
      MixedRowSound directData (36 : Fin 256) i := by
  apply mixed_rows_of_natural directData 36 28 mixed_dimension_code036
  intro j
  fin_cases j
  · exact mixed_row_code036_index000
  · exact mixed_row_code036_index001
  · exact mixed_row_code036_index002
  · exact mixed_row_code036_index003
  · exact mixed_row_code036_index004
  · exact mixed_row_code036_index005
  · exact mixed_row_code036_index006
  · exact mixed_row_code036_index007
  · exact mixed_row_code036_index008
  · exact mixed_row_code036_index009
  · exact mixed_row_code036_index010
  · exact mixed_row_code036_index011
  · exact mixed_row_code036_index012
  · exact mixed_row_code036_index013
  · exact mixed_row_code036_index014
  · exact mixed_row_code036_index015
  · exact mixed_row_code036_index016
  · exact mixed_row_code036_index017
  · exact mixed_row_code036_index018
  · exact mixed_row_code036_index019
  · exact mixed_row_code036_index020
  · exact mixed_row_code036_index021
  · exact mixed_row_code036_index022
  · exact mixed_row_code036_index023
  · exact mixed_row_code036_index024
  · exact mixed_row_code036_index025
  · exact mixed_row_code036_index026
  · exact mixed_row_code036_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
