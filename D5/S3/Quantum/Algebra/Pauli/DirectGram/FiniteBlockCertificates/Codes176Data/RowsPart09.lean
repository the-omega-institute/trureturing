/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart09
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart09.holo_row_code185_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code185_index000 :
    HoloNaturalRow directData (185 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 185 0 187 (sortPair 2 56) 1
  · change directData.holoMaps[185]!.pairNumbers[0]! = 187
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 187 (sortPair 2 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 56) 8 8 1 3 185
      masks002 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[0]! = 1
    rw [holo_signs_code185]
    decide
  · exact Or.inl rfl

theorem holo_row_code185_index001 :
    HoloNaturalRow directData (185 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 185 1 1594 (sortPair 30 49) 1
  · change directData.holoMaps[185]!.pairNumbers[1]! = 1594
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1594 (sortPair 30 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 49) 0 2 9 9 185
      masks030 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[1]! = 1
    rw [holo_signs_code185]
    decide
  · exact Or.inl rfl

theorem holo_row_code185_index002 :
    HoloNaturalRow directData (185 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 185 2 1663 (sortPair 32 47) 1
  · change directData.holoMaps[185]!.pairNumbers[2]! = 1663
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1663 (sortPair 32 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 47) 8 10 1 1 185
      masks032 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[2]! = 1
    rw [holo_signs_code185]
    decide
  · exact Or.inl rfl

theorem holo_row_code185_index003 :
    HoloNaturalRow directData (185 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 185 3 1631 (sortPair 31 50) (-1)
  · change directData.holoMaps[185]!.pairNumbers[3]! = 1631
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1631 (sortPair 31 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 50) 8 2 1 9 185
      masks031 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[3]! = (-1)
    rw [holo_signs_code185]
    decide
  · exact Or.inr rfl

theorem holo_row_code185_index004 :
    HoloNaturalRow directData (185 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 185 4 1698 (sortPair 33 48) (-1)
  · change directData.holoMaps[185]!.pairNumbers[4]! = 1698
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1698 (sortPair 33 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 48) 0 10 9 1 185
      masks033 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[4]! = (-1)
    rw [holo_signs_code185]
    decide
  · exact Or.inr rfl

theorem holo_row_code185_index005 :
    HoloNaturalRow directData (185 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 185 5 1404 (sortPair 25 54) (-1)
  · change directData.holoMaps[185]!.pairNumbers[5]! = 1404
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1404 (sortPair 25 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 54) 10 10 3 1 185
      masks025 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[5]! = (-1)
    rw [holo_signs_code185]
    decide
  · exact Or.inr rfl

theorem holo_row_code185_index006 :
    HoloNaturalRow directData (185 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 185 6 1090 (sortPair 18 55) (-1)
  · change directData.holoMaps[185]!.pairNumbers[6]! = 1090
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1090 (sortPair 18 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 55) 10 8 3 3 185
      masks018 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[6]! = (-1)
    rw [holo_signs_code185]
    decide
  · exact Or.inr rfl

theorem holo_row_code185_index007 :
    HoloNaturalRow directData (185 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 185 7 1899 (sortPair 39 66) (-1)
  · change directData.holoMaps[185]!.pairNumbers[7]! = 1899
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 1899 (sortPair 39 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 66) 9 8 0 3 185
      masks039 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[7]! = (-1)
    rw [holo_signs_code185]
    decide
  · exact Or.inr rfl

theorem holo_row_code185_index008 :
    HoloNaturalRow directData (185 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 185 8 2060 (sortPair 46 59) (-1)
  · change directData.holoMaps[185]!.pairNumbers[8]! = 2060
    rw [holo_numbers_code185]
    decide
  · exact row_decode_of_list_query directData 2060 (sortPair 46 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 59) 1 2 8 9 185
      masks046 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[185]!.signs[8]! = (-1)
    rw [holo_signs_code185]
    decide
  · exact Or.inr rfl

theorem holo_rows_code185 :
    ∀ i : Fin ((holoCoordinates directData).gram 185).dimension,
      HoloRowSound directData (185 : Fin 256) i := by
  apply holo_rows_of_natural directData 185 9 holo_dimension_code185
  intro j
  fin_cases j
  · exact holo_row_code185_index000
  · exact holo_row_code185_index001
  · exact holo_row_code185_index002
  · exact holo_row_code185_index003
  · exact holo_row_code185_index004
  · exact holo_row_code185_index005
  · exact holo_row_code185_index006
  · exact holo_row_code185_index007
  · exact holo_row_code185_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code185_index000 :
    MixedNaturalRow directData (185 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 185 0 190 (2,56) 1
  · change directData.mixedMaps[185]!.pairNumbers[0]! = 190
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,56) 8 8 1 3 185
      masks002 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[0]! = 1
    rw [mixed_signs_code185]
    decide
  · exact Or.inl rfl

theorem mixed_row_code185_index001 :
    MixedNaturalRow directData (185 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 185 1 2059 (30,49) 1
  · change directData.mixedMaps[185]!.pairNumbers[1]! = 2059
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,49) 0 2 9 9 185
      masks030 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[1]! = 1
    rw [mixed_signs_code185]
    decide
  · exact Or.inl rfl

theorem mixed_row_code185_index002 :
    MixedNaturalRow directData (185 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 185 2 2191 (32,47) 1
  · change directData.mixedMaps[185]!.pairNumbers[2]! = 2191
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,47) 8 10 1 1 185
      masks032 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[2]! = 1
    rw [mixed_signs_code185]
    decide
  · exact Or.inl rfl

theorem mixed_row_code185_index003 :
    MixedNaturalRow directData (185 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 185 3 2127 (31,50) (-1)
  · change directData.mixedMaps[185]!.pairNumbers[3]! = 2127
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,50) 8 2 1 9 185
      masks031 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[3]! = (-1)
    rw [mixed_signs_code185]
    decide
  · exact Or.inr rfl

theorem mixed_row_code185_index004 :
    MixedNaturalRow directData (185 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 185 4 2259 (33,48) (-1)
  · change directData.mixedMaps[185]!.pairNumbers[4]! = 2259
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,48) 0 10 9 1 185
      masks033 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[4]! = (-1)
    rw [mixed_signs_code185]
    decide
  · exact Or.inr rfl

theorem mixed_row_code185_index005 :
    MixedNaturalRow directData (185 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 185 5 1729 (25,54) (-1)
  · change directData.mixedMaps[185]!.pairNumbers[5]! = 1729
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,54) 10 10 3 1 185
      masks025 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[5]! = (-1)
    rw [mixed_signs_code185]
    decide
  · exact Or.inr rfl

theorem mixed_row_code185_index006 :
    MixedNaturalRow directData (185 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 185 6 1261 (18,55) (-1)
  · change directData.mixedMaps[185]!.pairNumbers[6]! = 1261
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,55) 10 8 3 3 185
      masks018 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[6]! = (-1)
    rw [mixed_signs_code185]
    decide
  · exact Or.inr rfl

theorem mixed_row_code185_index007 :
    MixedNaturalRow directData (185 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 185 7 3181 (47,32) 1
  · change directData.mixedMaps[185]!.pairNumbers[7]! = 3181
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,32) 1 1 8 10 185
      masks047 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[7]! = 1
    rw [mixed_signs_code185]
    decide
  · exact Or.inl rfl

theorem mixed_row_code185_index008 :
    MixedNaturalRow directData (185 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 185 8 3313 (49,30) 1
  · change directData.mixedMaps[185]!.pairNumbers[8]! = 3313
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,30) 9 9 0 2 185
      masks049 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[8]! = 1
    rw [mixed_signs_code185]
    decide
  · exact Or.inl rfl

theorem mixed_row_code185_index009 :
    MixedNaturalRow directData (185 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 185 9 3249 (48,33) (-1)
  · change directData.mixedMaps[185]!.pairNumbers[9]! = 3249
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,33) 9 1 0 10 185
      masks048 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[9]! = (-1)
    rw [mixed_signs_code185]
    decide
  · exact Or.inr rfl

theorem mixed_row_code185_index010 :
    MixedNaturalRow directData (185 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 185 10 3381 (50,31) (-1)
  · change directData.mixedMaps[185]!.pairNumbers[10]! = 3381
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,31) 1 9 8 2 185
      masks050 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[10]! = (-1)
    rw [mixed_signs_code185]
    decide
  · exact Or.inr rfl

theorem mixed_row_code185_index011 :
    MixedNaturalRow directData (185 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 185 11 3754 (56,2) 1
  · change directData.mixedMaps[185]!.pairNumbers[11]! = 3754
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,2) 1 3 8 8 185
      masks056 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[11]! = 1
    rw [mixed_signs_code185]
    decide
  · exact Or.inl rfl

theorem mixed_row_code185_index012 :
    MixedNaturalRow directData (185 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 185 12 3703 (55,18) (-1)
  · change directData.mixedMaps[185]!.pairNumbers[12]! = 3703
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,18) 3 3 10 8 185
      masks055 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[12]! = (-1)
    rw [mixed_signs_code185]
    decide
  · exact Or.inr rfl

theorem mixed_row_code185_index013 :
    MixedNaturalRow directData (185 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 185 13 3643 (54,25) (-1)
  · change directData.mixedMaps[185]!.pairNumbers[13]! = 3643
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,25) 3 1 10 10 185
      masks054 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[13]! = (-1)
    rw [mixed_signs_code185]
    decide
  · exact Or.inr rfl

theorem mixed_row_code185_index014 :
    MixedNaturalRow directData (185 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 185 14 2679 (39,66) (-1)
  · change directData.mixedMaps[185]!.pairNumbers[14]! = 2679
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,66) 9 8 0 3 185
      masks039 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[14]! = (-1)
    rw [mixed_signs_code185]
    decide
  · exact Or.inr rfl

theorem mixed_row_code185_index015 :
    MixedNaturalRow directData (185 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 185 15 3141 (46,59) (-1)
  · change directData.mixedMaps[185]!.pairNumbers[15]! = 3141
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,59) 1 2 8 9 185
      masks046 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[15]! = (-1)
    rw [mixed_signs_code185]
    decide
  · exact Or.inr rfl

theorem mixed_row_code185_index016 :
    MixedNaturalRow directData (185 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 185 16 3999 (59,46) (-1)
  · change directData.mixedMaps[185]!.pairNumbers[16]! = 3999
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,46) 8 9 1 2 185
      masks059 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[16]! = (-1)
    rw [mixed_signs_code185]
    decide
  · exact Or.inr rfl

theorem mixed_row_code185_index017 :
    MixedNaturalRow directData (185 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 185 17 4461 (66,39) (-1)
  · change directData.mixedMaps[185]!.pairNumbers[17]! = 4461
    rw [mixed_numbers_code185]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,39) 0 3 9 8 185
      masks066 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[185]!.signs[17]! = (-1)
    rw [mixed_signs_code185]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code185 :
    ∀ i : Fin ((mixedCoordinates directData).gram 185).dimension,
      MixedRowSound directData (185 : Fin 256) i := by
  apply mixed_rows_of_natural directData 185 18 mixed_dimension_code185
  intro j
  fin_cases j
  · exact mixed_row_code185_index000
  · exact mixed_row_code185_index001
  · exact mixed_row_code185_index002
  · exact mixed_row_code185_index003
  · exact mixed_row_code185_index004
  · exact mixed_row_code185_index005
  · exact mixed_row_code185_index006
  · exact mixed_row_code185_index007
  · exact mixed_row_code185_index008
  · exact mixed_row_code185_index009
  · exact mixed_row_code185_index010
  · exact mixed_row_code185_index011
  · exact mixed_row_code185_index012
  · exact mixed_row_code185_index013
  · exact mixed_row_code185_index014
  · exact mixed_row_code185_index015
  · exact mixed_row_code185_index016
  · exact mixed_row_code185_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
