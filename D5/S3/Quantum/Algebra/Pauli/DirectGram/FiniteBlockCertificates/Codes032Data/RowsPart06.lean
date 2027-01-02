/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart06.holo_row_code040_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code040_index000 :
    HoloNaturalRow directData (40 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 40 0 31 (sortPair 0 31) 1
  · change directData.holoMaps[40]!.pairNumbers[0]! = 31
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 31 (sortPair 0 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 31) 0 0 8 2 40
      masks000 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[0]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index001 :
    HoloNaturalRow directData (40 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 40 1 96 (sortPair 1 30) 1
  · change directData.holoMaps[40]!.pairNumbers[1]! = 96
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 96 (sortPair 1 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 30) 8 0 0 2 40
      masks001 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[1]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index002 :
    HoloNaturalRow directData (40 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 40 2 354 (sortPair 5 34) 1
  · change directData.holoMaps[40]!.pairNumbers[2]! = 354
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 354 (sortPair 5 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 34) 12 0 4 2 40
      masks005 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[2]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index003 :
    HoloNaturalRow directData (40 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 40 3 593 (sortPair 9 35) 1
  · change directData.holoMaps[40]!.pairNumbers[3]! = 593
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 593 (sortPair 9 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 35) 12 4 4 6 40
      masks009 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[3]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index004 :
    HoloNaturalRow directData (40 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 40 4 816 (sortPair 13 36) 1
  · change directData.holoMaps[40]!.pairNumbers[4]! = 816
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 816 (sortPair 13 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 36) 8 4 0 6 40
      masks013 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[4]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index005 :
    HoloNaturalRow directData (40 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 40 5 1851 (sortPair 38 46) 1
  · change directData.holoMaps[40]!.pairNumbers[5]! = 1851
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 1851 (sortPair 38 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 46) 9 0 1 2 40
      masks038 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[5]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index006 :
    HoloNaturalRow directData (40 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 40 6 2096 (sortPair 48 56) 1
  · change directData.holoMaps[40]!.pairNumbers[6]! = 2096
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 2096 (sortPair 48 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 56) 9 1 1 3 40
      masks048 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[6]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index007 :
    HoloNaturalRow directData (40 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 40 7 2241 (sortPair 58 66) 1
  · change directData.holoMaps[40]!.pairNumbers[7]! = 2241
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 2241 (sortPair 58 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 58 66) 8 1 0 3 40
      masks058 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[7]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index008 :
    HoloNaturalRow directData (40 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 40 8 164 (sortPair 2 33) 1
  · change directData.holoMaps[40]!.pairNumbers[8]! = 164
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 164 (sortPair 2 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 33) 8 8 0 10 40
      masks002 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[8]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index009 :
    HoloNaturalRow directData (40 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 40 9 227 (sortPair 3 32) 1
  · change directData.holoMaps[40]!.pairNumbers[9]! = 227
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 227 (sortPair 3 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 32) 0 8 8 10 40
      masks003 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[9]! = 1
    rw [holo_signs_code040]
    decide
  · exact Or.inl rfl

theorem holo_row_code040_index010 :
    HoloNaturalRow directData (40 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 40 10 1009 (sortPair 17 23) (-1)
  · change directData.holoMaps[40]!.pairNumbers[10]! = 1009
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 1009 (sortPair 17 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 23) 10 0 2 2 40
      masks017 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[10]! = (-1)
    rw [holo_signs_code040]
    decide
  · exact Or.inr rfl

theorem holo_row_code040_index011 :
    HoloNaturalRow directData (40 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 40 11 960 (sortPair 16 24) (-1)
  · change directData.holoMaps[40]!.pairNumbers[11]! = 960
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 960 (sortPair 16 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 24) 2 0 10 2 40
      masks016 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[11]! = (-1)
    rw [holo_signs_code040]
    decide
  · exact Or.inr rfl

theorem holo_row_code040_index012 :
    HoloNaturalRow directData (40 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 40 12 1108 (sortPair 19 25) (-1)
  · change directData.holoMaps[40]!.pairNumbers[12]! = 1108
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 1108 (sortPair 19 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 25) 2 8 10 10 40
      masks019 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[12]! = (-1)
    rw [holo_signs_code040]
    decide
  · exact Or.inr rfl

theorem holo_row_code040_index013 :
    HoloNaturalRow directData (40 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 40 13 1061 (sortPair 18 26) (-1)
  · change directData.holoMaps[40]!.pairNumbers[13]! = 1061
    rw [holo_numbers_code040]
    decide
  · exact row_decode_of_list_query directData 1061 (sortPair 18 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 26) 10 8 2 10 40
      masks018 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[40]!.signs[13]! = (-1)
    rw [holo_signs_code040]
    decide
  · exact Or.inr rfl

theorem holo_rows_code040 :
    ∀ i : Fin ((holoCoordinates directData).gram 40).dimension,
      HoloRowSound directData (40 : Fin 256) i := by
  apply holo_rows_of_natural directData 40 14 holo_dimension_code040
  intro j
  fin_cases j
  · exact holo_row_code040_index000
  · exact holo_row_code040_index001
  · exact holo_row_code040_index002
  · exact holo_row_code040_index003
  · exact holo_row_code040_index004
  · exact holo_row_code040_index005
  · exact holo_row_code040_index006
  · exact holo_row_code040_index007
  · exact holo_row_code040_index008
  · exact holo_row_code040_index009
  · exact holo_row_code040_index010
  · exact holo_row_code040_index011
  · exact holo_row_code040_index012
  · exact holo_row_code040_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code040_index000 :
    MixedNaturalRow directData (40 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 40 0 31 (0,31) 1
  · change directData.mixedMaps[40]!.pairNumbers[0]! = 31
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,31) 0 0 8 2 40
      masks000 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[0]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index001 :
    MixedNaturalRow directData (40 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 40 1 97 (1,30) 1
  · change directData.mixedMaps[40]!.pairNumbers[1]! = 97
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,30) 8 0 0 2 40
      masks001 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[1]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index002 :
    MixedNaturalRow directData (40 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 40 2 369 (5,34) 1
  · change directData.mixedMaps[40]!.pairNumbers[2]! = 369
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,34) 12 0 4 2 40
      masks005 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[2]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index003 :
    MixedNaturalRow directData (40 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 40 3 638 (9,35) 1
  · change directData.mixedMaps[40]!.pairNumbers[3]! = 638
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,35) 12 4 4 6 40
      masks009 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[3]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index004 :
    MixedNaturalRow directData (40 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 40 4 907 (13,36) 1
  · change directData.mixedMaps[40]!.pairNumbers[4]! = 907
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,36) 8 4 0 6 40
      masks013 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[4]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index005 :
    MixedNaturalRow directData (40 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 40 5 2592 (38,46) 1
  · change directData.mixedMaps[40]!.pairNumbers[5]! = 2592
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,46) 9 0 1 2 40
      masks038 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[5]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index006 :
    MixedNaturalRow directData (40 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 40 6 3272 (48,56) 1
  · change directData.mixedMaps[40]!.pairNumbers[6]! = 3272
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,56) 9 1 1 3 40
      masks048 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[6]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index007 :
    MixedNaturalRow directData (40 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 40 7 3952 (58,66) 1
  · change directData.mixedMaps[40]!.pairNumbers[7]! = 3952
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,66) 8 1 0 3 40
      masks058 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[7]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index008 :
    MixedNaturalRow directData (40 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 40 8 167 (2,33) 1
  · change directData.mixedMaps[40]!.pairNumbers[8]! = 167
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,33) 8 8 0 10 40
      masks002 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[8]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index009 :
    MixedNaturalRow directData (40 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 40 9 233 (3,32) 1
  · change directData.mixedMaps[40]!.pairNumbers[9]! = 233
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,32) 0 8 8 10 40
      masks003 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[9]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index010 :
    MixedNaturalRow directData (40 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 40 10 2011 (30,1) 1
  · change directData.mixedMaps[40]!.pairNumbers[10]! = 2011
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,1) 0 2 8 0 40
      masks030 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[10]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index011 :
    MixedNaturalRow directData (40 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 40 11 2283 (34,5) 1
  · change directData.mixedMaps[40]!.pairNumbers[11]! = 2283
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,5) 4 2 12 0 40
      masks034 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[11]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index012 :
    MixedNaturalRow directData (40 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 40 12 2354 (35,9) 1
  · change directData.mixedMaps[40]!.pairNumbers[12]! = 2354
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,9) 4 6 12 4 40
      masks035 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[12]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index013 :
    MixedNaturalRow directData (40 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 40 13 2425 (36,13) 1
  · change directData.mixedMaps[40]!.pairNumbers[13]! = 2425
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,13) 0 6 8 4 40
      masks036 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[13]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index014 :
    MixedNaturalRow directData (40 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 40 14 3120 (46,38) 1
  · change directData.mixedMaps[40]!.pairNumbers[14]! = 3120
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,38) 1 2 9 0 40
      masks046 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[14]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index015 :
    MixedNaturalRow directData (40 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 40 15 3800 (56,48) 1
  · change directData.mixedMaps[40]!.pairNumbers[15]! = 3800
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,48) 1 3 9 1 40
      masks056 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[15]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index016 :
    MixedNaturalRow directData (40 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 40 16 4480 (66,58) 1
  · change directData.mixedMaps[40]!.pairNumbers[16]! = 4480
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,58) 0 3 8 1 40
      masks066 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[16]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index017 :
    MixedNaturalRow directData (40 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 40 17 2077 (31,0) 1
  · change directData.mixedMaps[40]!.pairNumbers[17]! = 2077
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,0) 8 2 0 0 40
      masks031 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[17]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index018 :
    MixedNaturalRow directData (40 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 40 18 2147 (32,3) 1
  · change directData.mixedMaps[40]!.pairNumbers[18]! = 2147
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,3) 8 10 0 8 40
      masks032 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[18]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index019 :
    MixedNaturalRow directData (40 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 40 19 2213 (33,2) 1
  · change directData.mixedMaps[40]!.pairNumbers[19]! = 2213
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,2) 0 10 8 8 40
      masks033 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[19]! = 1
    rw [mixed_signs_code040]
    decide
  · exact Or.inl rfl

theorem mixed_row_code040_index020 :
    MixedNaturalRow directData (40 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 40 20 1558 (23,17) (-1)
  · change directData.mixedMaps[40]!.pairNumbers[20]! = 1558
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,17) 2 2 10 0 40
      masks023 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[20]! = (-1)
    rw [mixed_signs_code040]
    decide
  · exact Or.inr rfl

theorem mixed_row_code040_index021 :
    MixedNaturalRow directData (40 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 40 21 1624 (24,16) (-1)
  · change directData.mixedMaps[40]!.pairNumbers[21]! = 1624
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,16) 10 2 2 0 40
      masks024 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[21]! = (-1)
    rw [mixed_signs_code040]
    decide
  · exact Or.inr rfl

theorem mixed_row_code040_index022 :
    MixedNaturalRow directData (40 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 40 22 1694 (25,19) (-1)
  · change directData.mixedMaps[40]!.pairNumbers[22]! = 1694
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,19) 10 10 2 8 40
      masks025 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[22]! = (-1)
    rw [mixed_signs_code040]
    decide
  · exact Or.inr rfl

theorem mixed_row_code040_index023 :
    MixedNaturalRow directData (40 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 40 23 1760 (26,18) (-1)
  · change directData.mixedMaps[40]!.pairNumbers[23]! = 1760
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,18) 2 10 10 8 40
      masks026 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[23]! = (-1)
    rw [mixed_signs_code040]
    decide
  · exact Or.inr rfl

theorem mixed_row_code040_index024 :
    MixedNaturalRow directData (40 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 40 24 1096 (16,24) (-1)
  · change directData.mixedMaps[40]!.pairNumbers[24]! = 1096
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,24) 2 0 10 2 40
      masks016 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[24]! = (-1)
    rw [mixed_signs_code040]
    decide
  · exact Or.inr rfl

theorem mixed_row_code040_index025 :
    MixedNaturalRow directData (40 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 40 25 1162 (17,23) (-1)
  · change directData.mixedMaps[40]!.pairNumbers[25]! = 1162
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,23) 10 0 2 2 40
      masks017 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[25]! = (-1)
    rw [mixed_signs_code040]
    decide
  · exact Or.inr rfl

theorem mixed_row_code040_index026 :
    MixedNaturalRow directData (40 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 40 26 1232 (18,26) (-1)
  · change directData.mixedMaps[40]!.pairNumbers[26]! = 1232
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,26) 10 8 2 10 40
      masks018 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[26]! = (-1)
    rw [mixed_signs_code040]
    decide
  · exact Or.inr rfl

theorem mixed_row_code040_index027 :
    MixedNaturalRow directData (40 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 40 27 1298 (19,25) (-1)
  · change directData.mixedMaps[40]!.pairNumbers[27]! = 1298
    rw [mixed_numbers_code040]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,25) 2 8 10 10 40
      masks019 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[40]!.signs[27]! = (-1)
    rw [mixed_signs_code040]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code040 :
    ∀ i : Fin ((mixedCoordinates directData).gram 40).dimension,
      MixedRowSound directData (40 : Fin 256) i := by
  apply mixed_rows_of_natural directData 40 28 mixed_dimension_code040
  intro j
  fin_cases j
  · exact mixed_row_code040_index000
  · exact mixed_row_code040_index001
  · exact mixed_row_code040_index002
  · exact mixed_row_code040_index003
  · exact mixed_row_code040_index004
  · exact mixed_row_code040_index005
  · exact mixed_row_code040_index006
  · exact mixed_row_code040_index007
  · exact mixed_row_code040_index008
  · exact mixed_row_code040_index009
  · exact mixed_row_code040_index010
  · exact mixed_row_code040_index011
  · exact mixed_row_code040_index012
  · exact mixed_row_code040_index013
  · exact mixed_row_code040_index014
  · exact mixed_row_code040_index015
  · exact mixed_row_code040_index016
  · exact mixed_row_code040_index017
  · exact mixed_row_code040_index018
  · exact mixed_row_code040_index019
  · exact mixed_row_code040_index020
  · exact mixed_row_code040_index021
  · exact mixed_row_code040_index022
  · exact mixed_row_code040_index023
  · exact mixed_row_code040_index024
  · exact mixed_row_code040_index025
  · exact mixed_row_code040_index026
  · exact mixed_row_code040_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
