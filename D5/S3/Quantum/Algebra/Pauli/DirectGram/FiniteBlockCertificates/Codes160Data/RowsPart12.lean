/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart12.holo_row_code172_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code172_index000 :
    HoloNaturalRow directData (172 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 172 0 165 (sortPair 2 34) 1
  · change directData.holoMaps[172]!.pairNumbers[0]! = 165
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 165 (sortPair 2 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 34) 8 8 4 2 172
      masks002 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[0]! = 1
    rw [holo_signs_code172]
    decide
  · exact Or.inl rfl

theorem holo_row_code172_index001 :
    HoloNaturalRow directData (172 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 172 1 290 (sortPair 4 32) 1
  · change directData.holoMaps[172]!.pairNumbers[1]! = 290
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 290 (sortPair 4 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 32) 4 0 8 10 172
      masks004 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[1]! = 1
    rw [holo_signs_code172]
    decide
  · exact Or.inl rfl

theorem holo_row_code172_index002 :
    HoloNaturalRow directData (172 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 172 2 411 (sortPair 6 30) 1
  · change directData.holoMaps[172]!.pairNumbers[2]! = 411
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 411 (sortPair 6 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 30) 12 8 0 2 172
      masks006 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[2]! = 1
    rw [holo_signs_code172]
    decide
  · exact Or.inl rfl

theorem holo_row_code172_index003 :
    HoloNaturalRow directData (172 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 172 3 353 (sortPair 5 33) (-1)
  · change directData.holoMaps[172]!.pairNumbers[3]! = 353
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 353 (sortPair 5 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 33) 12 0 0 10 172
      masks005 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[3]! = (-1)
    rw [holo_signs_code172]
    decide
  · exact Or.inr rfl

theorem holo_row_code172_index004 :
    HoloNaturalRow directData (172 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 172 4 472 (sortPair 7 31) (-1)
  · change directData.holoMaps[172]!.pairNumbers[4]! = 472
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 472 (sortPair 7 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 31) 4 8 8 2 172
      masks007 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[4]! = (-1)
    rw [holo_signs_code172]
    decide
  · exact Or.inr rfl

theorem holo_row_code172_index005 :
    HoloNaturalRow directData (172 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 172 5 651 (sortPair 10 36) 1
  · change directData.holoMaps[172]!.pairNumbers[5]! = 651
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 651 (sortPair 10 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 36) 12 12 0 6 172
      masks010 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[5]! = 1
    rw [holo_signs_code172]
    decide
  · exact Or.inl rfl

theorem holo_row_code172_index006 :
    HoloNaturalRow directData (172 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 172 6 868 (sortPair 14 35) 1
  · change directData.holoMaps[172]!.pairNumbers[6]! = 868
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 868 (sortPair 14 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 35) 8 12 4 6 172
      masks014 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[6]! = 1
    rw [holo_signs_code172]
    decide
  · exact Or.inl rfl

theorem holo_row_code172_index007 :
    HoloNaturalRow directData (172 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 172 7 1155 (sortPair 20 25) (-1)
  · change directData.holoMaps[172]!.pairNumbers[7]! = 1155
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 1155 (sortPair 20 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 25) 6 0 10 10 172
      masks020 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[7]! = (-1)
    rw [holo_signs_code172]
    decide
  · exact Or.inr rfl

theorem holo_row_code172_index008 :
    HoloNaturalRow directData (172 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 172 8 1062 (sortPair 18 27) (-1)
  · change directData.holoMaps[172]!.pairNumbers[8]! = 1062
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 1062 (sortPair 18 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 27) 10 8 6 2 172
      masks018 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[8]! = (-1)
    rw [holo_signs_code172]
    decide
  · exact Or.inr rfl

theorem holo_rows_code172 :
    ∀ i : Fin ((holoCoordinates directData).gram 172).dimension,
      HoloRowSound directData (172 : Fin 256) i := by
  apply holo_rows_of_natural directData 172 9 holo_dimension_code172
  intro j
  fin_cases j
  · exact holo_row_code172_index000
  · exact holo_row_code172_index001
  · exact holo_row_code172_index002
  · exact holo_row_code172_index003
  · exact holo_row_code172_index004
  · exact holo_row_code172_index005
  · exact holo_row_code172_index006
  · exact holo_row_code172_index007
  · exact holo_row_code172_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code172_index000 :
    MixedNaturalRow directData (172 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 172 0 168 (2,34) 1
  · change directData.mixedMaps[172]!.pairNumbers[0]! = 168
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,34) 8 8 4 2 172
      masks002 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[0]! = 1
    rw [mixed_signs_code172]
    decide
  · exact Or.inl rfl

theorem mixed_row_code172_index001 :
    MixedNaturalRow directData (172 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 172 1 300 (4,32) 1
  · change directData.mixedMaps[172]!.pairNumbers[1]! = 300
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,32) 4 0 8 10 172
      masks004 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[1]! = 1
    rw [mixed_signs_code172]
    decide
  · exact Or.inl rfl

theorem mixed_row_code172_index002 :
    MixedNaturalRow directData (172 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 172 2 432 (6,30) 1
  · change directData.mixedMaps[172]!.pairNumbers[2]! = 432
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,30) 12 8 0 2 172
      masks006 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[2]! = 1
    rw [mixed_signs_code172]
    decide
  · exact Or.inl rfl

theorem mixed_row_code172_index003 :
    MixedNaturalRow directData (172 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 172 3 368 (5,33) (-1)
  · change directData.mixedMaps[172]!.pairNumbers[3]! = 368
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,33) 12 0 0 10 172
      masks005 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[3]! = (-1)
    rw [mixed_signs_code172]
    decide
  · exact Or.inr rfl

theorem mixed_row_code172_index004 :
    MixedNaturalRow directData (172 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 172 4 500 (7,31) (-1)
  · change directData.mixedMaps[172]!.pairNumbers[4]! = 500
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,31) 4 8 8 2 172
      masks007 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[4]! = (-1)
    rw [mixed_signs_code172]
    decide
  · exact Or.inr rfl

theorem mixed_row_code172_index005 :
    MixedNaturalRow directData (172 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 172 5 706 (10,36) 1
  · change directData.mixedMaps[172]!.pairNumbers[5]! = 706
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,36) 12 12 0 6 172
      masks010 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[5]! = 1
    rw [mixed_signs_code172]
    decide
  · exact Or.inl rfl

theorem mixed_row_code172_index006 :
    MixedNaturalRow directData (172 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 172 6 973 (14,35) 1
  · change directData.mixedMaps[172]!.pairNumbers[6]! = 973
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,35) 8 12 4 6 172
      masks014 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[6]! = 1
    rw [mixed_signs_code172]
    decide
  · exact Or.inl rfl

theorem mixed_row_code172_index007 :
    MixedNaturalRow directData (172 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 172 7 2016 (30,6) 1
  · change directData.mixedMaps[172]!.pairNumbers[7]! = 2016
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,6) 0 2 12 8 172
      masks030 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[7]! = 1
    rw [mixed_signs_code172]
    decide
  · exact Or.inl rfl

theorem mixed_row_code172_index008 :
    MixedNaturalRow directData (172 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 172 8 2148 (32,4) 1
  · change directData.mixedMaps[172]!.pairNumbers[8]! = 2148
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,4) 8 10 4 0 172
      masks032 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[8]! = 1
    rw [mixed_signs_code172]
    decide
  · exact Or.inl rfl

theorem mixed_row_code172_index009 :
    MixedNaturalRow directData (172 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 172 9 2084 (31,7) (-1)
  · change directData.mixedMaps[172]!.pairNumbers[9]! = 2084
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,7) 8 2 4 8 172
      masks031 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[9]! = (-1)
    rw [mixed_signs_code172]
    decide
  · exact Or.inr rfl

theorem mixed_row_code172_index010 :
    MixedNaturalRow directData (172 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 172 10 2216 (33,5) (-1)
  · change directData.mixedMaps[172]!.pairNumbers[10]! = 2216
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,5) 0 10 12 0 172
      masks033 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[10]! = (-1)
    rw [mixed_signs_code172]
    decide
  · exact Or.inr rfl

theorem mixed_row_code172_index011 :
    MixedNaturalRow directData (172 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 172 11 2280 (34,2) 1
  · change directData.mixedMaps[172]!.pairNumbers[11]! = 2280
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,2) 4 2 8 8 172
      masks034 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[11]! = 1
    rw [mixed_signs_code172]
    decide
  · exact Or.inl rfl

theorem mixed_row_code172_index012 :
    MixedNaturalRow directData (172 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 172 12 2359 (35,14) 1
  · change directData.mixedMaps[172]!.pairNumbers[12]! = 2359
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,14) 4 6 8 12 172
      masks035 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[12]! = 1
    rw [mixed_signs_code172]
    decide
  · exact Or.inl rfl

theorem mixed_row_code172_index013 :
    MixedNaturalRow directData (172 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 172 13 2422 (36,10) 1
  · change directData.mixedMaps[172]!.pairNumbers[13]! = 2422
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,10) 0 6 12 12 172
      masks036 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[13]! = 1
    rw [mixed_signs_code172]
    decide
  · exact Or.inl rfl

theorem mixed_row_code172_index014 :
    MixedNaturalRow directData (172 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 172 14 1695 (25,20) (-1)
  · change directData.mixedMaps[172]!.pairNumbers[14]! = 1695
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,20) 10 10 6 0 172
      masks025 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[14]! = (-1)
    rw [mixed_signs_code172]
    decide
  · exact Or.inr rfl

theorem mixed_row_code172_index015 :
    MixedNaturalRow directData (172 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 172 15 1827 (27,18) (-1)
  · change directData.mixedMaps[172]!.pairNumbers[15]! = 1827
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,18) 6 2 10 8 172
      masks027 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[15]! = (-1)
    rw [mixed_signs_code172]
    decide
  · exact Or.inr rfl

theorem mixed_row_code172_index016 :
    MixedNaturalRow directData (172 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 172 16 1233 (18,27) (-1)
  · change directData.mixedMaps[172]!.pairNumbers[16]! = 1233
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,27) 10 8 6 2 172
      masks018 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[16]! = (-1)
    rw [mixed_signs_code172]
    decide
  · exact Or.inr rfl

theorem mixed_row_code172_index017 :
    MixedNaturalRow directData (172 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 172 17 1365 (20,25) (-1)
  · change directData.mixedMaps[172]!.pairNumbers[17]! = 1365
    rw [mixed_numbers_code172]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,25) 6 0 10 10 172
      masks020 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[172]!.signs[17]! = (-1)
    rw [mixed_signs_code172]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code172 :
    ∀ i : Fin ((mixedCoordinates directData).gram 172).dimension,
      MixedRowSound directData (172 : Fin 256) i := by
  apply mixed_rows_of_natural directData 172 18 mixed_dimension_code172
  intro j
  fin_cases j
  · exact mixed_row_code172_index000
  · exact mixed_row_code172_index001
  · exact mixed_row_code172_index002
  · exact mixed_row_code172_index003
  · exact mixed_row_code172_index004
  · exact mixed_row_code172_index005
  · exact mixed_row_code172_index006
  · exact mixed_row_code172_index007
  · exact mixed_row_code172_index008
  · exact mixed_row_code172_index009
  · exact mixed_row_code172_index010
  · exact mixed_row_code172_index011
  · exact mixed_row_code172_index012
  · exact mixed_row_code172_index013
  · exact mixed_row_code172_index014
  · exact mixed_row_code172_index015
  · exact mixed_row_code172_index016
  · exact mixed_row_code172_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
