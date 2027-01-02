/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart12.holo_row_code142_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code142_index000 :
    HoloNaturalRow directData (142 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 142 0 151 (sortPair 2 20) 1
  · change directData.holoMaps[142]!.pairNumbers[0]! = 151
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 151 (sortPair 2 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 20) 8 8 6 0 142
      masks002 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[0]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_row_code142_index001 :
    HoloNaturalRow directData (142 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 142 1 276 (sortPair 4 18) 1
  · change directData.holoMaps[142]!.pairNumbers[1]! = 276
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 276 (sortPair 4 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 18) 4 0 10 8 142
      masks004 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[1]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_row_code142_index002 :
    HoloNaturalRow directData (142 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 142 2 397 (sortPair 6 16) 1
  · change directData.holoMaps[142]!.pairNumbers[2]! = 397
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 397 (sortPair 6 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 16) 12 8 2 0 142
      masks006 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[2]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_row_code142_index003 :
    HoloNaturalRow directData (142 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 142 3 339 (sortPair 5 19) (-1)
  · change directData.holoMaps[142]!.pairNumbers[3]! = 339
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 339 (sortPair 5 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 19) 12 0 2 8 142
      masks005 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[3]! = (-1)
    rw [holo_signs_code142]
    decide
  · exact Or.inr rfl

theorem holo_row_code142_index004 :
    HoloNaturalRow directData (142 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 142 4 458 (sortPair 7 17) (-1)
  · change directData.holoMaps[142]!.pairNumbers[4]! = 458
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 458 (sortPair 7 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 17) 4 8 10 0 142
      masks007 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[4]! = (-1)
    rw [holo_signs_code142]
    decide
  · exact Or.inr rfl

theorem holo_row_code142_index005 :
    HoloNaturalRow directData (142 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 142 5 637 (sortPair 10 22) 1
  · change directData.holoMaps[142]!.pairNumbers[5]! = 637
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 637 (sortPair 10 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 22) 12 12 2 4 142
      masks010 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[5]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_row_code142_index006 :
    HoloNaturalRow directData (142 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 142 6 854 (sortPair 14 21) 1
  · change directData.holoMaps[142]!.pairNumbers[6]! = 854
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 854 (sortPair 14 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 21) 8 12 6 4 142
      masks014 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[6]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_row_code142_index007 :
    HoloNaturalRow directData (142 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 142 7 1384 (sortPair 25 34) 1
  · change directData.holoMaps[142]!.pairNumbers[7]! = 1384
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 1384 (sortPair 25 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 34) 10 10 4 2 142
      masks025 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[7]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_row_code142_index008 :
    HoloNaturalRow directData (142 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 142 8 1463 (sortPair 27 32) 1
  · change directData.holoMaps[142]!.pairNumbers[8]! = 1463
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 1463 (sortPair 27 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 32) 6 2 8 10 142
      masks027 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[8]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_rows_code142 :
    ∀ i : Fin ((holoCoordinates directData).gram 142).dimension,
      HoloRowSound directData (142 : Fin 256) i := by
  apply holo_rows_of_natural directData 142 9 holo_dimension_code142
  intro j
  fin_cases j
  · exact holo_row_code142_index000
  · exact holo_row_code142_index001
  · exact holo_row_code142_index002
  · exact holo_row_code142_index003
  · exact holo_row_code142_index004
  · exact holo_row_code142_index005
  · exact holo_row_code142_index006
  · exact holo_row_code142_index007
  · exact holo_row_code142_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code142_index000 :
    MixedNaturalRow directData (142 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 142 0 154 (2,20) 1
  · change directData.mixedMaps[142]!.pairNumbers[0]! = 154
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,20) 8 8 6 0 142
      masks002 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[0]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index001 :
    MixedNaturalRow directData (142 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 142 1 286 (4,18) 1
  · change directData.mixedMaps[142]!.pairNumbers[1]! = 286
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,18) 4 0 10 8 142
      masks004 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[1]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index002 :
    MixedNaturalRow directData (142 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 142 2 418 (6,16) 1
  · change directData.mixedMaps[142]!.pairNumbers[2]! = 418
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,16) 12 8 2 0 142
      masks006 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[2]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index003 :
    MixedNaturalRow directData (142 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 142 3 354 (5,19) (-1)
  · change directData.mixedMaps[142]!.pairNumbers[3]! = 354
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,19) 12 0 2 8 142
      masks005 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[3]! = (-1)
    rw [mixed_signs_code142]
    decide
  · exact Or.inr rfl

theorem mixed_row_code142_index004 :
    MixedNaturalRow directData (142 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 142 4 486 (7,17) (-1)
  · change directData.mixedMaps[142]!.pairNumbers[4]! = 486
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,17) 4 8 10 0 142
      masks007 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[4]! = (-1)
    rw [mixed_signs_code142]
    decide
  · exact Or.inr rfl

theorem mixed_row_code142_index005 :
    MixedNaturalRow directData (142 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 142 5 692 (10,22) 1
  · change directData.mixedMaps[142]!.pairNumbers[5]! = 692
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,22) 12 12 2 4 142
      masks010 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[5]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index006 :
    MixedNaturalRow directData (142 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 142 6 959 (14,21) 1
  · change directData.mixedMaps[142]!.pairNumbers[6]! = 959
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,21) 8 12 6 4 142
      masks014 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[6]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index007 :
    MixedNaturalRow directData (142 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 142 7 1078 (16,6) 1
  · change directData.mixedMaps[142]!.pairNumbers[7]! = 1078
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,6) 2 0 12 8 142
      masks016 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[7]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index008 :
    MixedNaturalRow directData (142 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 142 8 1210 (18,4) 1
  · change directData.mixedMaps[142]!.pairNumbers[8]! = 1210
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,4) 10 8 4 0 142
      masks018 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[8]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index009 :
    MixedNaturalRow directData (142 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 142 9 1146 (17,7) (-1)
  · change directData.mixedMaps[142]!.pairNumbers[9]! = 1146
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,7) 10 0 4 8 142
      masks017 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[9]! = (-1)
    rw [mixed_signs_code142]
    decide
  · exact Or.inr rfl

theorem mixed_row_code142_index010 :
    MixedNaturalRow directData (142 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 142 10 1278 (19,5) (-1)
  · change directData.mixedMaps[142]!.pairNumbers[10]! = 1278
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,5) 2 8 12 0 142
      masks019 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[10]! = (-1)
    rw [mixed_signs_code142]
    decide
  · exact Or.inr rfl

theorem mixed_row_code142_index011 :
    MixedNaturalRow directData (142 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 142 11 1342 (20,2) 1
  · change directData.mixedMaps[142]!.pairNumbers[11]! = 1342
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,2) 6 0 8 8 142
      masks020 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[11]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index012 :
    MixedNaturalRow directData (142 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 142 12 1421 (21,14) 1
  · change directData.mixedMaps[142]!.pairNumbers[12]! = 1421
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,14) 6 4 8 12 142
      masks021 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[12]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index013 :
    MixedNaturalRow directData (142 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 142 13 1484 (22,10) 1
  · change directData.mixedMaps[142]!.pairNumbers[13]! = 1484
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,10) 2 4 12 12 142
      masks022 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[13]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index014 :
    MixedNaturalRow directData (142 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 142 14 1709 (25,34) 1
  · change directData.mixedMaps[142]!.pairNumbers[14]! = 1709
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,34) 10 10 4 2 142
      masks025 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[14]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index015 :
    MixedNaturalRow directData (142 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 142 15 1841 (27,32) 1
  · change directData.mixedMaps[142]!.pairNumbers[15]! = 1841
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,32) 6 2 8 10 142
      masks027 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[15]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index016 :
    MixedNaturalRow directData (142 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 142 16 2171 (32,27) 1
  · change directData.mixedMaps[142]!.pairNumbers[16]! = 2171
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,27) 8 10 6 2 142
      masks032 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[16]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_row_code142_index017 :
    MixedNaturalRow directData (142 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 142 17 2303 (34,25) 1
  · change directData.mixedMaps[142]!.pairNumbers[17]! = 2303
    rw [mixed_numbers_code142]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,25) 4 2 10 10 142
      masks034 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[142]!.signs[17]! = 1
    rw [mixed_signs_code142]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code142 :
    ∀ i : Fin ((mixedCoordinates directData).gram 142).dimension,
      MixedRowSound directData (142 : Fin 256) i := by
  apply mixed_rows_of_natural directData 142 18 mixed_dimension_code142
  intro j
  fin_cases j
  · exact mixed_row_code142_index000
  · exact mixed_row_code142_index001
  · exact mixed_row_code142_index002
  · exact mixed_row_code142_index003
  · exact mixed_row_code142_index004
  · exact mixed_row_code142_index005
  · exact mixed_row_code142_index006
  · exact mixed_row_code142_index007
  · exact mixed_row_code142_index008
  · exact mixed_row_code142_index009
  · exact mixed_row_code142_index010
  · exact mixed_row_code142_index011
  · exact mixed_row_code142_index012
  · exact mixed_row_code142_index013
  · exact mixed_row_code142_index014
  · exact mixed_row_code142_index015
  · exact mixed_row_code142_index016
  · exact mixed_row_code142_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
