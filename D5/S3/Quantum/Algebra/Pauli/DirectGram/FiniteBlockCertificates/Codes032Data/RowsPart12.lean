/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart12.holo_row_code046_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code046_index000 :
    HoloNaturalRow directData (46 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 46 0 93 (sortPair 1 27) 1
  · change directData.holoMaps[46]!.pairNumbers[0]! = 93
    rw [holo_numbers_code046]
    decide
  · exact row_decode_of_list_query directData 93 (sortPair 1 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 27) 8 0 6 2 46
      masks001 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[46]!.signs[0]! = 1
    rw [holo_signs_code046]
    decide
  · exact Or.inl rfl

theorem holo_row_code046_index001 :
    HoloNaturalRow directData (46 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 46 1 282 (sortPair 4 24) 1
  · change directData.holoMaps[46]!.pairNumbers[1]! = 282
    rw [holo_numbers_code046]
    decide
  · exact row_decode_of_list_query directData 282 (sortPair 4 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 24) 4 0 10 2 46
      masks004 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[46]!.signs[1]! = 1
    rw [holo_signs_code046]
    decide
  · exact Or.inl rfl

theorem holo_row_code046_index002 :
    HoloNaturalRow directData (46 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 46 2 343 (sortPair 5 23) 1
  · change directData.holoMaps[46]!.pairNumbers[2]! = 343
    rw [holo_numbers_code046]
    decide
  · exact row_decode_of_list_query directData 343 (sortPair 5 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 23) 12 0 2 2 46
      masks005 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[46]!.signs[2]! = 1
    rw [holo_signs_code046]
    decide
  · exact Or.inl rfl

theorem holo_row_code046_index003 :
    HoloNaturalRow directData (46 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 46 3 407 (sortPair 6 26) 1
  · change directData.holoMaps[46]!.pairNumbers[3]! = 407
    rw [holo_numbers_code046]
    decide
  · exact row_decode_of_list_query directData 407 (sortPair 6 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 26) 12 8 2 10 46
      masks006 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[46]!.signs[3]! = 1
    rw [holo_signs_code046]
    decide
  · exact Or.inl rfl

theorem holo_row_code046_index004 :
    HoloNaturalRow directData (46 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 46 4 466 (sortPair 7 25) 1
  · change directData.holoMaps[46]!.pairNumbers[4]! = 466
    rw [holo_numbers_code046]
    decide
  · exact row_decode_of_list_query directData 466 (sortPair 7 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 25) 4 8 10 10 46
      masks007 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[46]!.signs[4]! = 1
    rw [holo_signs_code046]
    decide
  · exact Or.inl rfl

theorem holo_row_code046_index005 :
    HoloNaturalRow directData (46 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 46 5 587 (sortPair 9 29) 1
  · change directData.holoMaps[46]!.pairNumbers[5]! = 587
    rw [holo_numbers_code046]
    decide
  · exact row_decode_of_list_query directData 587 (sortPair 9 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 29) 12 4 2 6 46
      masks009 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[46]!.signs[5]! = 1
    rw [holo_signs_code046]
    decide
  · exact Or.inl rfl

theorem holo_row_code046_index006 :
    HoloNaturalRow directData (46 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 46 6 808 (sortPair 13 28) 1
  · change directData.holoMaps[46]!.pairNumbers[6]! = 808
    rw [holo_numbers_code046]
    decide
  · exact row_decode_of_list_query directData 808 (sortPair 13 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 28) 8 4 6 6 46
      masks013 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[46]!.signs[6]! = 1
    rw [holo_signs_code046]
    decide
  · exact Or.inl rfl

theorem holo_row_code046_index007 :
    HoloNaturalRow directData (46 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 46 7 1020 (sortPair 17 34) (-1)
  · change directData.holoMaps[46]!.pairNumbers[7]! = 1020
    rw [holo_numbers_code046]
    decide
  · exact row_decode_of_list_query directData 1020 (sortPair 17 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 34) 10 0 4 2 46
      masks017 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[46]!.signs[7]! = (-1)
    rw [holo_signs_code046]
    decide
  · exact Or.inr rfl

theorem holo_row_code046_index008 :
    HoloNaturalRow directData (46 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 46 8 1161 (sortPair 20 31) (-1)
  · change directData.holoMaps[46]!.pairNumbers[8]! = 1161
    rw [holo_numbers_code046]
    decide
  · exact row_decode_of_list_query directData 1161 (sortPair 20 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 31) 6 0 8 2 46
      masks020 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[46]!.signs[8]! = (-1)
    rw [holo_signs_code046]
    decide
  · exact Or.inr rfl

theorem holo_rows_code046 :
    ∀ i : Fin ((holoCoordinates directData).gram 46).dimension,
      HoloRowSound directData (46 : Fin 256) i := by
  apply holo_rows_of_natural directData 46 9 holo_dimension_code046
  intro j
  fin_cases j
  · exact holo_row_code046_index000
  · exact holo_row_code046_index001
  · exact holo_row_code046_index002
  · exact holo_row_code046_index003
  · exact holo_row_code046_index004
  · exact holo_row_code046_index005
  · exact holo_row_code046_index006
  · exact holo_row_code046_index007
  · exact holo_row_code046_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code046_index000 :
    MixedNaturalRow directData (46 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 46 0 94 (1,27) 1
  · change directData.mixedMaps[46]!.pairNumbers[0]! = 94
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,27) 8 0 6 2 46
      masks001 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[0]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index001 :
    MixedNaturalRow directData (46 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 46 1 292 (4,24) 1
  · change directData.mixedMaps[46]!.pairNumbers[1]! = 292
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,24) 4 0 10 2 46
      masks004 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[1]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index002 :
    MixedNaturalRow directData (46 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 46 2 358 (5,23) 1
  · change directData.mixedMaps[46]!.pairNumbers[2]! = 358
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,23) 12 0 2 2 46
      masks005 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[2]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index003 :
    MixedNaturalRow directData (46 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 46 3 428 (6,26) 1
  · change directData.mixedMaps[46]!.pairNumbers[3]! = 428
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,26) 12 8 2 10 46
      masks006 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[3]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index004 :
    MixedNaturalRow directData (46 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 46 4 494 (7,25) 1
  · change directData.mixedMaps[46]!.pairNumbers[4]! = 494
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,25) 4 8 10 10 46
      masks007 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[4]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index005 :
    MixedNaturalRow directData (46 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 46 5 632 (9,29) 1
  · change directData.mixedMaps[46]!.pairNumbers[5]! = 632
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,29) 12 4 2 6 46
      masks009 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[5]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index006 :
    MixedNaturalRow directData (46 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 46 6 899 (13,28) 1
  · change directData.mixedMaps[46]!.pairNumbers[6]! = 899
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,28) 8 4 6 6 46
      masks013 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[6]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index007 :
    MixedNaturalRow directData (46 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 46 7 1546 (23,5) 1
  · change directData.mixedMaps[46]!.pairNumbers[7]! = 1546
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,5) 2 2 12 0 46
      masks023 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[7]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index008 :
    MixedNaturalRow directData (46 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 46 8 1612 (24,4) 1
  · change directData.mixedMaps[46]!.pairNumbers[8]! = 1612
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,4) 10 2 4 0 46
      masks024 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[8]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index009 :
    MixedNaturalRow directData (46 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 46 9 1682 (25,7) 1
  · change directData.mixedMaps[46]!.pairNumbers[9]! = 1682
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,7) 10 10 4 8 46
      masks025 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[9]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index010 :
    MixedNaturalRow directData (46 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 46 10 1748 (26,6) 1
  · change directData.mixedMaps[46]!.pairNumbers[10]! = 1748
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,6) 2 10 12 8 46
      masks026 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[10]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index011 :
    MixedNaturalRow directData (46 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 46 11 1810 (27,1) 1
  · change directData.mixedMaps[46]!.pairNumbers[11]! = 1810
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,1) 6 2 8 0 46
      masks027 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[11]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index012 :
    MixedNaturalRow directData (46 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 46 12 1889 (28,13) 1
  · change directData.mixedMaps[46]!.pairNumbers[12]! = 1889
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,13) 6 6 8 4 46
      masks028 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[12]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index013 :
    MixedNaturalRow directData (46 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 46 13 1952 (29,9) 1
  · change directData.mixedMaps[46]!.pairNumbers[13]! = 1952
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,9) 2 6 12 4 46
      masks029 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[13]! = 1
    rw [mixed_signs_code046]
    decide
  · exact Or.inl rfl

theorem mixed_row_code046_index014 :
    MixedNaturalRow directData (46 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 46 14 1173 (17,34) (-1)
  · change directData.mixedMaps[46]!.pairNumbers[14]! = 1173
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,34) 10 0 4 2 46
      masks017 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[14]! = (-1)
    rw [mixed_signs_code046]
    decide
  · exact Or.inr rfl

theorem mixed_row_code046_index015 :
    MixedNaturalRow directData (46 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 46 15 1371 (20,31) (-1)
  · change directData.mixedMaps[46]!.pairNumbers[15]! = 1371
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,31) 6 0 8 2 46
      masks020 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[15]! = (-1)
    rw [mixed_signs_code046]
    decide
  · exact Or.inr rfl

theorem mixed_row_code046_index016 :
    MixedNaturalRow directData (46 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 46 16 2097 (31,20) (-1)
  · change directData.mixedMaps[46]!.pairNumbers[16]! = 2097
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,20) 8 2 6 0 46
      masks031 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[16]! = (-1)
    rw [mixed_signs_code046]
    decide
  · exact Or.inr rfl

theorem mixed_row_code046_index017 :
    MixedNaturalRow directData (46 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 46 17 2295 (34,17) (-1)
  · change directData.mixedMaps[46]!.pairNumbers[17]! = 2295
    rw [mixed_numbers_code046]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,17) 4 2 10 0 46
      masks034 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[46]!.signs[17]! = (-1)
    rw [mixed_signs_code046]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code046 :
    ∀ i : Fin ((mixedCoordinates directData).gram 46).dimension,
      MixedRowSound directData (46 : Fin 256) i := by
  apply mixed_rows_of_natural directData 46 18 mixed_dimension_code046
  intro j
  fin_cases j
  · exact mixed_row_code046_index000
  · exact mixed_row_code046_index001
  · exact mixed_row_code046_index002
  · exact mixed_row_code046_index003
  · exact mixed_row_code046_index004
  · exact mixed_row_code046_index005
  · exact mixed_row_code046_index006
  · exact mixed_row_code046_index007
  · exact mixed_row_code046_index008
  · exact mixed_row_code046_index009
  · exact mixed_row_code046_index010
  · exact mixed_row_code046_index011
  · exact mixed_row_code046_index012
  · exact mixed_row_code046_index013
  · exact mixed_row_code046_index014
  · exact mixed_row_code046_index015
  · exact mixed_row_code046_index016
  · exact mixed_row_code046_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
