/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart12.holo_row_code236_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code236_index000 :
    HoloNaturalRow directData (236 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 236 0 166 (sortPair 2 35) 1
  · change directData.holoMaps[236]!.pairNumbers[0]! = 166
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 166 (sortPair 2 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 35) 8 8 4 6 236
      masks002 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[0]! = 1
    rw [holo_signs_code236]
    decide
  · exact Or.inl rfl

theorem holo_row_code236_index001 :
    HoloNaturalRow directData (236 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 236 1 532 (sortPair 8 32) 1
  · change directData.holoMaps[236]!.pairNumbers[1]! = 532
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 532 (sortPair 8 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 32) 4 4 8 10 236
      masks008 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[1]! = 1
    rw [holo_signs_code236]
    decide
  · exact Or.inl rfl

theorem holo_row_code236_index002 :
    HoloNaturalRow directData (236 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 236 2 645 (sortPair 10 30) 1
  · change directData.holoMaps[236]!.pairNumbers[2]! = 645
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 645 (sortPair 10 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 30) 12 12 0 2 236
      masks010 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[2]! = 1
    rw [holo_signs_code236]
    decide
  · exact Or.inl rfl

theorem holo_row_code236_index003 :
    HoloNaturalRow directData (236 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 236 3 591 (sortPair 9 33) (-1)
  · change directData.holoMaps[236]!.pairNumbers[3]! = 591
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 591 (sortPair 9 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 33) 12 4 0 10 236
      masks009 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[3]! = (-1)
    rw [holo_signs_code236]
    decide
  · exact Or.inr rfl

theorem holo_row_code236_index004 :
    HoloNaturalRow directData (236 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 236 4 702 (sortPair 11 31) (-1)
  · change directData.holoMaps[236]!.pairNumbers[4]! = 702
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 702 (sortPair 11 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 31) 4 12 8 2 236
      masks011 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[4]! = (-1)
    rw [holo_signs_code236]
    decide
  · exact Or.inr rfl

theorem holo_row_code236_index005 :
    HoloNaturalRow directData (236 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 236 5 417 (sortPair 6 36) (-1)
  · change directData.holoMaps[236]!.pairNumbers[5]! = 417
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 417 (sortPair 6 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 36) 12 8 0 6 236
      masks006 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[5]! = (-1)
    rw [holo_signs_code236]
    decide
  · exact Or.inr rfl

theorem holo_row_code236_index006 :
    HoloNaturalRow directData (236 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 236 6 867 (sortPair 14 34) (-1)
  · change directData.holoMaps[236]!.pairNumbers[6]! = 867
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 867 (sortPair 14 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 34) 8 12 4 2 236
      masks014 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[6]! = (-1)
    rw [holo_signs_code236]
    decide
  · exact Or.inr rfl

theorem holo_row_code236_index007 :
    HoloNaturalRow directData (236 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 236 7 1201 (sortPair 21 25) (-1)
  · change directData.holoMaps[236]!.pairNumbers[7]! = 1201
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 1201 (sortPair 21 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 25) 6 4 10 10 236
      masks021 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[7]! = (-1)
    rw [holo_signs_code236]
    decide
  · exact Or.inr rfl

theorem holo_row_code236_index008 :
    HoloNaturalRow directData (236 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 236 8 1063 (sortPair 18 28) (-1)
  · change directData.holoMaps[236]!.pairNumbers[8]! = 1063
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 1063 (sortPair 18 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 28) 10 8 6 6 236
      masks018 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[8]! = (-1)
    rw [holo_signs_code236]
    decide
  · exact Or.inr rfl

theorem holo_rows_code236 :
    ∀ i : Fin ((holoCoordinates directData).gram 236).dimension,
      HoloRowSound directData (236 : Fin 256) i := by
  apply holo_rows_of_natural directData 236 9 holo_dimension_code236
  intro j
  fin_cases j
  · exact holo_row_code236_index000
  · exact holo_row_code236_index001
  · exact holo_row_code236_index002
  · exact holo_row_code236_index003
  · exact holo_row_code236_index004
  · exact holo_row_code236_index005
  · exact holo_row_code236_index006
  · exact holo_row_code236_index007
  · exact holo_row_code236_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code236_index000 :
    MixedNaturalRow directData (236 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 236 0 169 (2,35) 1
  · change directData.mixedMaps[236]!.pairNumbers[0]! = 169
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,35) 8 8 4 6 236
      masks002 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[0]! = 1
    rw [mixed_signs_code236]
    decide
  · exact Or.inl rfl

theorem mixed_row_code236_index001 :
    MixedNaturalRow directData (236 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 236 1 568 (8,32) 1
  · change directData.mixedMaps[236]!.pairNumbers[1]! = 568
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,32) 4 4 8 10 236
      masks008 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[1]! = 1
    rw [mixed_signs_code236]
    decide
  · exact Or.inl rfl

theorem mixed_row_code236_index002 :
    MixedNaturalRow directData (236 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 236 2 700 (10,30) 1
  · change directData.mixedMaps[236]!.pairNumbers[2]! = 700
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,30) 12 12 0 2 236
      masks010 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[2]! = 1
    rw [mixed_signs_code236]
    decide
  · exact Or.inl rfl

theorem mixed_row_code236_index003 :
    MixedNaturalRow directData (236 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 236 3 636 (9,33) (-1)
  · change directData.mixedMaps[236]!.pairNumbers[3]! = 636
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,33) 12 4 0 10 236
      masks009 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[3]! = (-1)
    rw [mixed_signs_code236]
    decide
  · exact Or.inr rfl

theorem mixed_row_code236_index004 :
    MixedNaturalRow directData (236 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 236 4 768 (11,31) (-1)
  · change directData.mixedMaps[236]!.pairNumbers[4]! = 768
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,31) 4 12 8 2 236
      masks011 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[4]! = (-1)
    rw [mixed_signs_code236]
    decide
  · exact Or.inr rfl

theorem mixed_row_code236_index005 :
    MixedNaturalRow directData (236 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 236 5 438 (6,36) (-1)
  · change directData.mixedMaps[236]!.pairNumbers[5]! = 438
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,36) 12 8 0 6 236
      masks006 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[5]! = (-1)
    rw [mixed_signs_code236]
    decide
  · exact Or.inr rfl

theorem mixed_row_code236_index006 :
    MixedNaturalRow directData (236 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 236 6 972 (14,34) (-1)
  · change directData.mixedMaps[236]!.pairNumbers[6]! = 972
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,34) 8 12 4 2 236
      masks014 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[6]! = (-1)
    rw [mixed_signs_code236]
    decide
  · exact Or.inr rfl

theorem mixed_row_code236_index007 :
    MixedNaturalRow directData (236 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 236 7 2020 (30,10) 1
  · change directData.mixedMaps[236]!.pairNumbers[7]! = 2020
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,10) 0 2 12 12 236
      masks030 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[7]! = 1
    rw [mixed_signs_code236]
    decide
  · exact Or.inl rfl

theorem mixed_row_code236_index008 :
    MixedNaturalRow directData (236 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 236 8 2152 (32,8) 1
  · change directData.mixedMaps[236]!.pairNumbers[8]! = 2152
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,8) 8 10 4 4 236
      masks032 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[8]! = 1
    rw [mixed_signs_code236]
    decide
  · exact Or.inl rfl

theorem mixed_row_code236_index009 :
    MixedNaturalRow directData (236 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 236 9 2088 (31,11) (-1)
  · change directData.mixedMaps[236]!.pairNumbers[9]! = 2088
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,11) 8 2 4 12 236
      masks031 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[9]! = (-1)
    rw [mixed_signs_code236]
    decide
  · exact Or.inr rfl

theorem mixed_row_code236_index010 :
    MixedNaturalRow directData (236 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 236 10 2220 (33,9) (-1)
  · change directData.mixedMaps[236]!.pairNumbers[10]! = 2220
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,9) 0 10 12 4 236
      masks033 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[10]! = (-1)
    rw [mixed_signs_code236]
    decide
  · exact Or.inr rfl

theorem mixed_row_code236_index011 :
    MixedNaturalRow directData (236 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 236 11 2347 (35,2) 1
  · change directData.mixedMaps[236]!.pairNumbers[11]! = 2347
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,2) 4 6 8 8 236
      masks035 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[11]! = 1
    rw [mixed_signs_code236]
    decide
  · exact Or.inl rfl

theorem mixed_row_code236_index012 :
    MixedNaturalRow directData (236 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 236 12 2292 (34,14) (-1)
  · change directData.mixedMaps[236]!.pairNumbers[12]! = 2292
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,14) 4 2 8 12 236
      masks034 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[12]! = (-1)
    rw [mixed_signs_code236]
    decide
  · exact Or.inr rfl

theorem mixed_row_code236_index013 :
    MixedNaturalRow directData (236 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 236 13 2418 (36,6) (-1)
  · change directData.mixedMaps[236]!.pairNumbers[13]! = 2418
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,6) 0 6 12 8 236
      masks036 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[13]! = (-1)
    rw [mixed_signs_code236]
    decide
  · exact Or.inr rfl

theorem mixed_row_code236_index014 :
    MixedNaturalRow directData (236 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 236 14 1696 (25,21) (-1)
  · change directData.mixedMaps[236]!.pairNumbers[14]! = 1696
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,21) 10 10 6 4 236
      masks025 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[14]! = (-1)
    rw [mixed_signs_code236]
    decide
  · exact Or.inr rfl

theorem mixed_row_code236_index015 :
    MixedNaturalRow directData (236 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 236 15 1894 (28,18) (-1)
  · change directData.mixedMaps[236]!.pairNumbers[15]! = 1894
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,18) 6 6 10 8 236
      masks028 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[15]! = (-1)
    rw [mixed_signs_code236]
    decide
  · exact Or.inr rfl

theorem mixed_row_code236_index016 :
    MixedNaturalRow directData (236 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 236 16 1234 (18,28) (-1)
  · change directData.mixedMaps[236]!.pairNumbers[16]! = 1234
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,28) 10 8 6 6 236
      masks018 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[16]! = (-1)
    rw [mixed_signs_code236]
    decide
  · exact Or.inr rfl

theorem mixed_row_code236_index017 :
    MixedNaturalRow directData (236 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 236 17 1432 (21,25) (-1)
  · change directData.mixedMaps[236]!.pairNumbers[17]! = 1432
    rw [mixed_numbers_code236]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,25) 6 4 10 10 236
      masks021 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[236]!.signs[17]! = (-1)
    rw [mixed_signs_code236]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code236 :
    ∀ i : Fin ((mixedCoordinates directData).gram 236).dimension,
      MixedRowSound directData (236 : Fin 256) i := by
  apply mixed_rows_of_natural directData 236 18 mixed_dimension_code236
  intro j
  fin_cases j
  · exact mixed_row_code236_index000
  · exact mixed_row_code236_index001
  · exact mixed_row_code236_index002
  · exact mixed_row_code236_index003
  · exact mixed_row_code236_index004
  · exact mixed_row_code236_index005
  · exact mixed_row_code236_index006
  · exact mixed_row_code236_index007
  · exact mixed_row_code236_index008
  · exact mixed_row_code236_index009
  · exact mixed_row_code236_index010
  · exact mixed_row_code236_index011
  · exact mixed_row_code236_index012
  · exact mixed_row_code236_index013
  · exact mixed_row_code236_index014
  · exact mixed_row_code236_index015
  · exact mixed_row_code236_index016
  · exact mixed_row_code236_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
