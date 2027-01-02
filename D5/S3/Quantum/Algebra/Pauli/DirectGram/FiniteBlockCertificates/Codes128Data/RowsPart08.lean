/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart08.holo_row_code138_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code138_index000 :
    HoloNaturalRow directData (138 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 138 0 18 (sortPair 0 18) 1
  · change directData.holoMaps[138]!.pairNumbers[0]! = 18
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 18 (sortPair 0 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 18) 0 0 10 8 138
      masks000 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[0]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index001 :
    HoloNaturalRow directData (138 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 138 1 147 (sortPair 2 16) 1
  · change directData.holoMaps[138]!.pairNumbers[1]! = 147
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 147 (sortPair 2 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 16) 8 8 2 0 138
      masks002 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[1]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index002 :
    HoloNaturalRow directData (138 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 138 2 401 (sortPair 6 20) 1
  · change directData.holoMaps[138]!.pairNumbers[2]! = 401
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 401 (sortPair 6 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 20) 12 8 6 0 138
      masks006 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[2]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index003 :
    HoloNaturalRow directData (138 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 138 3 636 (sortPair 10 21) 1
  · change directData.holoMaps[138]!.pairNumbers[3]! = 636
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 636 (sortPair 10 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 21) 12 12 6 4 138
      masks010 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[3]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index004 :
    HoloNaturalRow directData (138 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 138 4 855 (sortPair 14 22) 1
  · change directData.holoMaps[138]!.pairNumbers[4]! = 855
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 855 (sortPair 14 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 22) 8 12 2 4 138
      masks014 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[4]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index005 :
    HoloNaturalRow directData (138 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 138 5 1877 (sortPair 39 44) 1
  · change directData.holoMaps[138]!.pairNumbers[5]! = 1877
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 1877 (sortPair 39 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 44) 9 8 3 0 138
      masks039 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[5]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index006 :
    HoloNaturalRow directData (138 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 138 6 2112 (sortPair 49 54) 1
  · change directData.holoMaps[138]!.pairNumbers[6]! = 2112
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 2112 (sortPair 49 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 54) 9 9 3 1 138
      masks049 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[6]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index007 :
    HoloNaturalRow directData (138 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 138 7 2247 (sortPair 59 64) 1
  · change directData.holoMaps[138]!.pairNumbers[7]! = 2247
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 2247 (sortPair 59 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 59 64) 8 9 2 1 138
      masks059 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[7]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index008 :
    HoloNaturalRow directData (138 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 138 8 85 (sortPair 1 19) (-1)
  · change directData.holoMaps[138]!.pairNumbers[8]! = 85
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 85 (sortPair 1 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 19) 8 0 2 8 138
      masks001 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[8]! = (-1)
    rw [holo_signs_code138]
    decide
  · exact Or.inr rfl

theorem holo_row_code138_index009 :
    HoloNaturalRow directData (138 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 138 9 212 (sortPair 3 17) (-1)
  · change directData.holoMaps[138]!.pairNumbers[9]! = 212
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 212 (sortPair 3 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 17) 0 8 10 0 138
      masks003 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[9]! = (-1)
    rw [holo_signs_code138]
    decide
  · exact Or.inr rfl

theorem holo_row_code138_index010 :
    HoloNaturalRow directData (138 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 138 10 1297 (sortPair 23 32) 1
  · change directData.holoMaps[138]!.pairNumbers[10]! = 1297
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 1297 (sortPair 23 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 32) 2 2 8 10 138
      masks023 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[10]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index011 :
    HoloNaturalRow directData (138 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 138 11 1380 (sortPair 25 30) 1
  · change directData.holoMaps[138]!.pairNumbers[11]! = 1380
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 1380 (sortPair 25 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 30) 10 10 0 2 138
      masks025 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[11]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index012 :
    HoloNaturalRow directData (138 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 138 12 1341 (sortPair 24 33) (-1)
  · change directData.holoMaps[138]!.pairNumbers[12]! = 1341
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 1341 (sortPair 24 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 33) 10 2 0 10 138
      masks024 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[12]! = (-1)
    rw [holo_signs_code138]
    decide
  · exact Or.inr rfl

theorem holo_row_code138_index013 :
    HoloNaturalRow directData (138 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 138 13 1422 (sortPair 26 31) (-1)
  · change directData.holoMaps[138]!.pairNumbers[13]! = 1422
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 1422 (sortPair 26 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 31) 2 10 8 2 138
      masks026 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[13]! = (-1)
    rw [holo_signs_code138]
    decide
  · exact Or.inr rfl

theorem holo_rows_code138 :
    ∀ i : Fin ((holoCoordinates directData).gram 138).dimension,
      HoloRowSound directData (138 : Fin 256) i := by
  apply holo_rows_of_natural directData 138 14 holo_dimension_code138
  intro j
  fin_cases j
  · exact holo_row_code138_index000
  · exact holo_row_code138_index001
  · exact holo_row_code138_index002
  · exact holo_row_code138_index003
  · exact holo_row_code138_index004
  · exact holo_row_code138_index005
  · exact holo_row_code138_index006
  · exact holo_row_code138_index007
  · exact holo_row_code138_index008
  · exact holo_row_code138_index009
  · exact holo_row_code138_index010
  · exact holo_row_code138_index011
  · exact holo_row_code138_index012
  · exact holo_row_code138_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code138_index000 :
    MixedNaturalRow directData (138 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 138 0 18 (0,18) 1
  · change directData.mixedMaps[138]!.pairNumbers[0]! = 18
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,18) 0 0 10 8 138
      masks000 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[0]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index001 :
    MixedNaturalRow directData (138 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 138 1 150 (2,16) 1
  · change directData.mixedMaps[138]!.pairNumbers[1]! = 150
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,16) 8 8 2 0 138
      masks002 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[1]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index002 :
    MixedNaturalRow directData (138 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 138 2 422 (6,20) 1
  · change directData.mixedMaps[138]!.pairNumbers[2]! = 422
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,20) 12 8 6 0 138
      masks006 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[2]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index003 :
    MixedNaturalRow directData (138 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 138 3 691 (10,21) 1
  · change directData.mixedMaps[138]!.pairNumbers[3]! = 691
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,21) 12 12 6 4 138
      masks010 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[3]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index004 :
    MixedNaturalRow directData (138 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 138 4 960 (14,22) 1
  · change directData.mixedMaps[138]!.pairNumbers[4]! = 960
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,22) 8 12 2 4 138
      masks014 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[4]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index005 :
    MixedNaturalRow directData (138 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 138 5 2657 (39,44) 1
  · change directData.mixedMaps[138]!.pairNumbers[5]! = 2657
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,44) 9 8 3 0 138
      masks039 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[5]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index006 :
    MixedNaturalRow directData (138 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 138 6 3337 (49,54) 1
  · change directData.mixedMaps[138]!.pairNumbers[6]! = 3337
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,54) 9 9 3 1 138
      masks049 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[6]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index007 :
    MixedNaturalRow directData (138 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 138 7 4017 (59,64) 1
  · change directData.mixedMaps[138]!.pairNumbers[7]! = 4017
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,64) 8 9 2 1 138
      masks059 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[7]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index008 :
    MixedNaturalRow directData (138 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 138 8 86 (1,19) (-1)
  · change directData.mixedMaps[138]!.pairNumbers[8]! = 86
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,19) 8 0 2 8 138
      masks001 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[8]! = (-1)
    rw [mixed_signs_code138]
    decide
  · exact Or.inr rfl

theorem mixed_row_code138_index009 :
    MixedNaturalRow directData (138 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 138 9 218 (3,17) (-1)
  · change directData.mixedMaps[138]!.pairNumbers[9]! = 218
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,17) 0 8 10 0 138
      masks003 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[9]! = (-1)
    rw [mixed_signs_code138]
    decide
  · exact Or.inr rfl

theorem mixed_row_code138_index010 :
    MixedNaturalRow directData (138 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 138 10 1074 (16,2) 1
  · change directData.mixedMaps[138]!.pairNumbers[10]! = 1074
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,2) 2 0 8 8 138
      masks016 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[10]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index011 :
    MixedNaturalRow directData (138 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 138 11 1346 (20,6) 1
  · change directData.mixedMaps[138]!.pairNumbers[11]! = 1346
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,6) 6 0 12 8 138
      masks020 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[11]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index012 :
    MixedNaturalRow directData (138 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 138 12 1417 (21,10) 1
  · change directData.mixedMaps[138]!.pairNumbers[12]! = 1417
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,10) 6 4 12 12 138
      masks021 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[12]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index013 :
    MixedNaturalRow directData (138 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 138 13 1488 (22,14) 1
  · change directData.mixedMaps[138]!.pairNumbers[13]! = 1488
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,14) 2 4 8 12 138
      masks022 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[13]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index014 :
    MixedNaturalRow directData (138 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 138 14 2987 (44,39) 1
  · change directData.mixedMaps[138]!.pairNumbers[14]! = 2987
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,39) 3 0 9 8 138
      masks044 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[14]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index015 :
    MixedNaturalRow directData (138 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 138 15 3667 (54,49) 1
  · change directData.mixedMaps[138]!.pairNumbers[15]! = 3667
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,49) 3 1 9 9 138
      masks054 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[15]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index016 :
    MixedNaturalRow directData (138 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 138 16 4347 (64,59) 1
  · change directData.mixedMaps[138]!.pairNumbers[16]! = 4347
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,59) 2 1 8 9 138
      masks064 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[16]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index017 :
    MixedNaturalRow directData (138 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 138 17 1206 (18,0) 1
  · change directData.mixedMaps[138]!.pairNumbers[17]! = 1206
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,0) 10 8 0 0 138
      masks018 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[17]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index018 :
    MixedNaturalRow directData (138 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 138 18 1142 (17,3) (-1)
  · change directData.mixedMaps[138]!.pairNumbers[18]! = 1142
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,3) 10 0 0 8 138
      masks017 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[18]! = (-1)
    rw [mixed_signs_code138]
    decide
  · exact Or.inr rfl

theorem mixed_row_code138_index019 :
    MixedNaturalRow directData (138 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 138 19 1274 (19,1) (-1)
  · change directData.mixedMaps[138]!.pairNumbers[19]! = 1274
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,1) 2 8 8 0 138
      masks019 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[19]! = (-1)
    rw [mixed_signs_code138]
    decide
  · exact Or.inr rfl

theorem mixed_row_code138_index020 :
    MixedNaturalRow directData (138 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 138 20 1573 (23,32) 1
  · change directData.mixedMaps[138]!.pairNumbers[20]! = 1573
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,32) 2 2 8 10 138
      masks023 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[20]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index021 :
    MixedNaturalRow directData (138 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 138 21 1705 (25,30) 1
  · change directData.mixedMaps[138]!.pairNumbers[21]! = 1705
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,30) 10 10 0 2 138
      masks025 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[21]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index022 :
    MixedNaturalRow directData (138 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 138 22 1641 (24,33) (-1)
  · change directData.mixedMaps[138]!.pairNumbers[22]! = 1641
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,33) 10 2 0 10 138
      masks024 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[22]! = (-1)
    rw [mixed_signs_code138]
    decide
  · exact Or.inr rfl

theorem mixed_row_code138_index023 :
    MixedNaturalRow directData (138 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 138 23 1773 (26,31) (-1)
  · change directData.mixedMaps[138]!.pairNumbers[23]! = 1773
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,31) 2 10 8 2 138
      masks026 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[23]! = (-1)
    rw [mixed_signs_code138]
    decide
  · exact Or.inr rfl

theorem mixed_row_code138_index024 :
    MixedNaturalRow directData (138 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 138 24 2035 (30,25) 1
  · change directData.mixedMaps[138]!.pairNumbers[24]! = 2035
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,25) 0 2 10 10 138
      masks030 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[24]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index025 :
    MixedNaturalRow directData (138 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 138 25 2167 (32,23) 1
  · change directData.mixedMaps[138]!.pairNumbers[25]! = 2167
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,23) 8 10 2 2 138
      masks032 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[25]! = 1
    rw [mixed_signs_code138]
    decide
  · exact Or.inl rfl

theorem mixed_row_code138_index026 :
    MixedNaturalRow directData (138 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 138 26 2103 (31,26) (-1)
  · change directData.mixedMaps[138]!.pairNumbers[26]! = 2103
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,26) 8 2 2 10 138
      masks031 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[26]! = (-1)
    rw [mixed_signs_code138]
    decide
  · exact Or.inr rfl

theorem mixed_row_code138_index027 :
    MixedNaturalRow directData (138 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 138 27 2235 (33,24) (-1)
  · change directData.mixedMaps[138]!.pairNumbers[27]! = 2235
    rw [mixed_numbers_code138]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,24) 0 10 10 2 138
      masks033 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[138]!.signs[27]! = (-1)
    rw [mixed_signs_code138]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code138 :
    ∀ i : Fin ((mixedCoordinates directData).gram 138).dimension,
      MixedRowSound directData (138 : Fin 256) i := by
  apply mixed_rows_of_natural directData 138 28 mixed_dimension_code138
  intro j
  fin_cases j
  · exact mixed_row_code138_index000
  · exact mixed_row_code138_index001
  · exact mixed_row_code138_index002
  · exact mixed_row_code138_index003
  · exact mixed_row_code138_index004
  · exact mixed_row_code138_index005
  · exact mixed_row_code138_index006
  · exact mixed_row_code138_index007
  · exact mixed_row_code138_index008
  · exact mixed_row_code138_index009
  · exact mixed_row_code138_index010
  · exact mixed_row_code138_index011
  · exact mixed_row_code138_index012
  · exact mixed_row_code138_index013
  · exact mixed_row_code138_index014
  · exact mixed_row_code138_index015
  · exact mixed_row_code138_index016
  · exact mixed_row_code138_index017
  · exact mixed_row_code138_index018
  · exact mixed_row_code138_index019
  · exact mixed_row_code138_index020
  · exact mixed_row_code138_index021
  · exact mixed_row_code138_index022
  · exact mixed_row_code138_index023
  · exact mixed_row_code138_index024
  · exact mixed_row_code138_index025
  · exact mixed_row_code138_index026
  · exact mixed_row_code138_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
