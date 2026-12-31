/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart00.holo_row_code160_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code160_index000 :
    HoloNaturalRow directData (160 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 160 0 33 (sortPair 0 33) 1
  · change directData.holoMaps[160]!.pairNumbers[0]! = 33
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 33 (sortPair 0 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 33) 0 0 0 10 160
      masks000 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[0]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index001 :
    HoloNaturalRow directData (160 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 160 1 225 (sortPair 3 30) 1
  · change directData.holoMaps[160]!.pairNumbers[1]! = 225
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 225 (sortPair 3 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 30) 0 8 0 2 160
      masks003 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[1]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index002 :
    HoloNaturalRow directData (160 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 160 2 475 (sortPair 7 34) 1
  · change directData.holoMaps[160]!.pairNumbers[2]! = 475
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 475 (sortPair 7 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 34) 4 8 4 2 160
      masks007 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[2]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index003 :
    HoloNaturalRow directData (160 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 160 3 706 (sortPair 11 35) 1
  · change directData.holoMaps[160]!.pairNumbers[3]! = 706
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 706 (sortPair 11 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 35) 4 12 4 6 160
      masks011 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[3]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index004 :
    HoloNaturalRow directData (160 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 160 4 921 (sortPair 15 36) 1
  · change directData.holoMaps[160]!.pairNumbers[4]! = 921
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 921 (sortPair 15 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 36) 0 12 0 6 160
      masks015 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[4]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index005 :
    HoloNaturalRow directData (160 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 160 5 1906 (sortPair 40 46) 1
  · change directData.holoMaps[160]!.pairNumbers[5]! = 1906
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 1906 (sortPair 40 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 46) 1 8 1 2 160
      masks040 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[5]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index006 :
    HoloNaturalRow directData (160 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 160 6 2131 (sortPair 50 56) 1
  · change directData.holoMaps[160]!.pairNumbers[6]! = 2131
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 2131 (sortPair 50 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 56) 1 9 1 3 160
      masks050 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[6]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index007 :
    HoloNaturalRow directData (160 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 160 7 2256 (sortPair 60 66) 1
  · change directData.holoMaps[160]!.pairNumbers[7]! = 2256
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 2256 (sortPair 60 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 60 66) 0 9 0 3 160
      masks060 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[7]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index008 :
    HoloNaturalRow directData (160 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 160 8 162 (sortPair 2 31) (-1)
  · change directData.holoMaps[160]!.pairNumbers[8]! = 162
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 162 (sortPair 2 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 31) 8 8 8 2 160
      masks002 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[8]! = (-1)
    rw [holo_signs_code160]
    decide
  · exact Or.inr rfl

theorem holo_row_code160_index009 :
    HoloNaturalRow directData (160 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 160 9 98 (sortPair 1 32) (-1)
  · change directData.holoMaps[160]!.pairNumbers[9]! = 98
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 98 (sortPair 1 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 32) 8 0 8 10 160
      masks001 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[9]! = (-1)
    rw [holo_signs_code160]
    decide
  · exact Or.inr rfl

theorem holo_row_code160_index010 :
    HoloNaturalRow directData (160 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 160 10 1106 (sortPair 19 23) (-1)
  · change directData.holoMaps[160]!.pairNumbers[10]! = 1106
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 1106 (sortPair 19 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 23) 2 8 2 2 160
      masks019 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[10]! = (-1)
    rw [holo_signs_code160]
    decide
  · exact Or.inr rfl

theorem holo_row_code160_index011 :
    HoloNaturalRow directData (160 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 160 11 962 (sortPair 16 26) (-1)
  · change directData.holoMaps[160]!.pairNumbers[11]! = 962
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 962 (sortPair 16 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 26) 2 0 2 10 160
      masks016 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[11]! = (-1)
    rw [holo_signs_code160]
    decide
  · exact Or.inr rfl

theorem holo_row_code160_index012 :
    HoloNaturalRow directData (160 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 160 12 1011 (sortPair 17 25) 1
  · change directData.holoMaps[160]!.pairNumbers[12]! = 1011
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 1011 (sortPair 17 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 25) 10 0 10 10 160
      masks017 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[12]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_row_code160_index013 :
    HoloNaturalRow directData (160 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 160 13 1059 (sortPair 18 24) 1
  · change directData.holoMaps[160]!.pairNumbers[13]! = 1059
    rw [holo_numbers_code160]
    decide
  · exact row_decode_of_list_query directData 1059 (sortPair 18 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 24) 10 8 10 2 160
      masks018 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[160]!.signs[13]! = 1
    rw [holo_signs_code160]
    decide
  · exact Or.inl rfl

theorem holo_rows_code160 :
    ∀ i : Fin ((holoCoordinates directData).gram 160).dimension,
      HoloRowSound directData (160 : Fin 256) i := by
  apply holo_rows_of_natural directData 160 14 holo_dimension_code160
  intro j
  fin_cases j
  · exact holo_row_code160_index000
  · exact holo_row_code160_index001
  · exact holo_row_code160_index002
  · exact holo_row_code160_index003
  · exact holo_row_code160_index004
  · exact holo_row_code160_index005
  · exact holo_row_code160_index006
  · exact holo_row_code160_index007
  · exact holo_row_code160_index008
  · exact holo_row_code160_index009
  · exact holo_row_code160_index010
  · exact holo_row_code160_index011
  · exact holo_row_code160_index012
  · exact holo_row_code160_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code160_index000 :
    MixedNaturalRow directData (160 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 160 0 33 (0,33) 1
  · change directData.mixedMaps[160]!.pairNumbers[0]! = 33
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,33) 0 0 0 10 160
      masks000 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[0]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index001 :
    MixedNaturalRow directData (160 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 160 1 231 (3,30) 1
  · change directData.mixedMaps[160]!.pairNumbers[1]! = 231
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,30) 0 8 0 2 160
      masks003 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[1]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index002 :
    MixedNaturalRow directData (160 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 160 2 503 (7,34) 1
  · change directData.mixedMaps[160]!.pairNumbers[2]! = 503
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,34) 4 8 4 2 160
      masks007 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[2]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index003 :
    MixedNaturalRow directData (160 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 160 3 772 (11,35) 1
  · change directData.mixedMaps[160]!.pairNumbers[3]! = 772
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,35) 4 12 4 6 160
      masks011 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[3]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index004 :
    MixedNaturalRow directData (160 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 160 4 1041 (15,36) 1
  · change directData.mixedMaps[160]!.pairNumbers[4]! = 1041
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,36) 0 12 0 6 160
      masks015 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[4]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index005 :
    MixedNaturalRow directData (160 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 160 5 2726 (40,46) 1
  · change directData.mixedMaps[160]!.pairNumbers[5]! = 2726
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,46) 1 8 1 2 160
      masks040 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[5]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index006 :
    MixedNaturalRow directData (160 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 160 6 3406 (50,56) 1
  · change directData.mixedMaps[160]!.pairNumbers[6]! = 3406
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,56) 1 9 1 3 160
      masks050 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[6]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index007 :
    MixedNaturalRow directData (160 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 160 7 4086 (60,66) 1
  · change directData.mixedMaps[160]!.pairNumbers[7]! = 4086
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,66) 0 9 0 3 160
      masks060 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[7]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index008 :
    MixedNaturalRow directData (160 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 160 8 165 (2,31) (-1)
  · change directData.mixedMaps[160]!.pairNumbers[8]! = 165
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,31) 8 8 8 2 160
      masks002 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[8]! = (-1)
    rw [mixed_signs_code160]
    decide
  · exact Or.inr rfl

theorem mixed_row_code160_index009 :
    MixedNaturalRow directData (160 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 160 9 99 (1,32) (-1)
  · change directData.mixedMaps[160]!.pairNumbers[9]! = 99
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,32) 8 0 8 10 160
      masks001 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[9]! = (-1)
    rw [mixed_signs_code160]
    decide
  · exact Or.inr rfl

theorem mixed_row_code160_index010 :
    MixedNaturalRow directData (160 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 160 10 2013 (30,3) 1
  · change directData.mixedMaps[160]!.pairNumbers[10]! = 2013
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,3) 0 2 0 8 160
      masks030 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[10]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index011 :
    MixedNaturalRow directData (160 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 160 11 2285 (34,7) 1
  · change directData.mixedMaps[160]!.pairNumbers[11]! = 2285
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,7) 4 2 4 8 160
      masks034 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[11]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index012 :
    MixedNaturalRow directData (160 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 160 12 2356 (35,11) 1
  · change directData.mixedMaps[160]!.pairNumbers[12]! = 2356
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,11) 4 6 4 12 160
      masks035 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[12]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index013 :
    MixedNaturalRow directData (160 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 160 13 2427 (36,15) 1
  · change directData.mixedMaps[160]!.pairNumbers[13]! = 2427
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,15) 0 6 0 12 160
      masks036 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[13]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index014 :
    MixedNaturalRow directData (160 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 160 14 3122 (46,40) 1
  · change directData.mixedMaps[160]!.pairNumbers[14]! = 3122
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,40) 1 2 1 8 160
      masks046 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[14]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index015 :
    MixedNaturalRow directData (160 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 160 15 3802 (56,50) 1
  · change directData.mixedMaps[160]!.pairNumbers[15]! = 3802
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,50) 1 3 1 9 160
      masks056 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[15]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index016 :
    MixedNaturalRow directData (160 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 160 16 4482 (66,60) 1
  · change directData.mixedMaps[160]!.pairNumbers[16]! = 4482
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,60) 0 3 0 9 160
      masks066 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[16]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index017 :
    MixedNaturalRow directData (160 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 160 17 2211 (33,0) 1
  · change directData.mixedMaps[160]!.pairNumbers[17]! = 2211
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,0) 0 10 0 0 160
      masks033 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[17]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index018 :
    MixedNaturalRow directData (160 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 160 18 2145 (32,1) (-1)
  · change directData.mixedMaps[160]!.pairNumbers[18]! = 2145
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,1) 8 10 8 0 160
      masks032 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[18]! = (-1)
    rw [mixed_signs_code160]
    decide
  · exact Or.inr rfl

theorem mixed_row_code160_index019 :
    MixedNaturalRow directData (160 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 160 19 2079 (31,2) (-1)
  · change directData.mixedMaps[160]!.pairNumbers[19]! = 2079
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,2) 8 2 8 8 160
      masks031 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[19]! = (-1)
    rw [mixed_signs_code160]
    decide
  · exact Or.inr rfl

theorem mixed_row_code160_index020 :
    MixedNaturalRow directData (160 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 160 20 1560 (23,19) (-1)
  · change directData.mixedMaps[160]!.pairNumbers[20]! = 1560
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,19) 2 2 2 8 160
      masks023 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[20]! = (-1)
    rw [mixed_signs_code160]
    decide
  · exact Or.inr rfl

theorem mixed_row_code160_index021 :
    MixedNaturalRow directData (160 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 160 21 1758 (26,16) (-1)
  · change directData.mixedMaps[160]!.pairNumbers[21]! = 1758
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,16) 2 10 2 0 160
      masks026 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[21]! = (-1)
    rw [mixed_signs_code160]
    decide
  · exact Or.inr rfl

theorem mixed_row_code160_index022 :
    MixedNaturalRow directData (160 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 160 22 1692 (25,17) 1
  · change directData.mixedMaps[160]!.pairNumbers[22]! = 1692
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,17) 10 10 10 0 160
      masks025 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[22]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index023 :
    MixedNaturalRow directData (160 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 160 23 1626 (24,18) 1
  · change directData.mixedMaps[160]!.pairNumbers[23]! = 1626
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,18) 10 2 10 8 160
      masks024 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[23]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index024 :
    MixedNaturalRow directData (160 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 160 24 1098 (16,26) (-1)
  · change directData.mixedMaps[160]!.pairNumbers[24]! = 1098
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,26) 2 0 2 10 160
      masks016 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[24]! = (-1)
    rw [mixed_signs_code160]
    decide
  · exact Or.inr rfl

theorem mixed_row_code160_index025 :
    MixedNaturalRow directData (160 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 160 25 1296 (19,23) (-1)
  · change directData.mixedMaps[160]!.pairNumbers[25]! = 1296
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,23) 2 8 2 2 160
      masks019 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[25]! = (-1)
    rw [mixed_signs_code160]
    decide
  · exact Or.inr rfl

theorem mixed_row_code160_index026 :
    MixedNaturalRow directData (160 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 160 26 1230 (18,24) 1
  · change directData.mixedMaps[160]!.pairNumbers[26]! = 1230
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,24) 10 8 10 2 160
      masks018 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[26]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_row_code160_index027 :
    MixedNaturalRow directData (160 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 160 27 1164 (17,25) 1
  · change directData.mixedMaps[160]!.pairNumbers[27]! = 1164
    rw [mixed_numbers_code160]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,25) 10 0 10 10 160
      masks017 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[160]!.signs[27]! = 1
    rw [mixed_signs_code160]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code160 :
    ∀ i : Fin ((mixedCoordinates directData).gram 160).dimension,
      MixedRowSound directData (160 : Fin 256) i := by
  apply mixed_rows_of_natural directData 160 28 mixed_dimension_code160
  intro j
  fin_cases j
  · exact mixed_row_code160_index000
  · exact mixed_row_code160_index001
  · exact mixed_row_code160_index002
  · exact mixed_row_code160_index003
  · exact mixed_row_code160_index004
  · exact mixed_row_code160_index005
  · exact mixed_row_code160_index006
  · exact mixed_row_code160_index007
  · exact mixed_row_code160_index008
  · exact mixed_row_code160_index009
  · exact mixed_row_code160_index010
  · exact mixed_row_code160_index011
  · exact mixed_row_code160_index012
  · exact mixed_row_code160_index013
  · exact mixed_row_code160_index014
  · exact mixed_row_code160_index015
  · exact mixed_row_code160_index016
  · exact mixed_row_code160_index017
  · exact mixed_row_code160_index018
  · exact mixed_row_code160_index019
  · exact mixed_row_code160_index020
  · exact mixed_row_code160_index021
  · exact mixed_row_code160_index022
  · exact mixed_row_code160_index023
  · exact mixed_row_code160_index024
  · exact mixed_row_code160_index025
  · exact mixed_row_code160_index026
  · exact mixed_row_code160_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
