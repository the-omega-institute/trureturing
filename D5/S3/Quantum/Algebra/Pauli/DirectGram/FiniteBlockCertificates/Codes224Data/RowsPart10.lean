/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart10
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart10.holo_row_code234_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code234_index000 :
    HoloNaturalRow directData (234 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 234 0 160 (sortPair 2 29) 1
  · change directData.holoMaps[234]!.pairNumbers[0]! = 160
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 160 (sortPair 2 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 29) 8 8 2 6 234
      masks002 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[0]! = 1
    rw [holo_signs_code234]
    decide
  · exact Or.inl rfl

theorem holo_row_code234_index001 :
    HoloNaturalRow directData (234 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 234 1 751 (sortPair 12 25) 1
  · change directData.holoMaps[234]!.pairNumbers[1]! = 751
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 751 (sortPair 12 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 25) 0 4 10 10 234
      masks012 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[1]! = 1
    rw [holo_signs_code234]
    decide
  · exact Or.inl rfl

theorem holo_row_code234_index002 :
    HoloNaturalRow directData (234 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 234 2 856 (sortPair 14 23) 1
  · change directData.holoMaps[234]!.pairNumbers[2]! = 856
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 856 (sortPair 14 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 23) 8 12 2 2 234
      masks014 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[2]! = 1
    rw [holo_signs_code234]
    decide
  · exact Or.inl rfl

theorem holo_row_code234_index003 :
    HoloNaturalRow directData (234 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 234 3 806 (sortPair 13 26) (-1)
  · change directData.holoMaps[234]!.pairNumbers[3]! = 806
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 806 (sortPair 13 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 26) 8 4 2 10 234
      masks013 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[3]! = (-1)
    rw [holo_signs_code234]
    decide
  · exact Or.inr rfl

theorem holo_row_code234_index004 :
    HoloNaturalRow directData (234 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 234 4 909 (sortPair 15 24) (-1)
  · change directData.holoMaps[234]!.pairNumbers[4]! = 909
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 909 (sortPair 15 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 24) 0 12 10 2 234
      masks015 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[4]! = (-1)
    rw [holo_signs_code234]
    decide
  · exact Or.inr rfl

theorem holo_row_code234_index005 :
    HoloNaturalRow directData (234 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 234 5 642 (sortPair 10 27) (-1)
  · change directData.holoMaps[234]!.pairNumbers[5]! = 642
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 642 (sortPair 10 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 27) 12 12 6 2 234
      masks010 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[5]! = (-1)
    rw [holo_signs_code234]
    decide
  · exact Or.inr rfl

theorem holo_row_code234_index006 :
    HoloNaturalRow directData (234 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 234 6 409 (sortPair 6 28) (-1)
  · change directData.holoMaps[234]!.pairNumbers[6]! = 409
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 409 (sortPair 6 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 28) 12 8 6 6 234
      masks006 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[6]! = (-1)
    rw [holo_signs_code234]
    decide
  · exact Or.inr rfl

theorem holo_row_code234_index007 :
    HoloNaturalRow directData (234 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 234 7 1071 (sortPair 18 36) (-1)
  · change directData.holoMaps[234]!.pairNumbers[7]! = 1071
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 1071 (sortPair 18 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 36) 10 8 0 6 234
      masks018 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[7]! = (-1)
    rw [holo_signs_code234]
    decide
  · exact Or.inr rfl

theorem holo_row_code234_index008 :
    HoloNaturalRow directData (234 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 234 8 1253 (sortPair 22 32) (-1)
  · change directData.holoMaps[234]!.pairNumbers[8]! = 1253
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 1253 (sortPair 22 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 32) 2 4 8 10 234
      masks022 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[8]! = (-1)
    rw [holo_signs_code234]
    decide
  · exact Or.inr rfl

theorem holo_rows_code234 :
    ∀ i : Fin ((holoCoordinates directData).gram 234).dimension,
      HoloRowSound directData (234 : Fin 256) i := by
  apply holo_rows_of_natural directData 234 9 holo_dimension_code234
  intro j
  fin_cases j
  · exact holo_row_code234_index000
  · exact holo_row_code234_index001
  · exact holo_row_code234_index002
  · exact holo_row_code234_index003
  · exact holo_row_code234_index004
  · exact holo_row_code234_index005
  · exact holo_row_code234_index006
  · exact holo_row_code234_index007
  · exact holo_row_code234_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code234_index000 :
    MixedNaturalRow directData (234 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 234 0 163 (2,29) 1
  · change directData.mixedMaps[234]!.pairNumbers[0]! = 163
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,29) 8 8 2 6 234
      masks002 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[0]! = 1
    rw [mixed_signs_code234]
    decide
  · exact Or.inl rfl

theorem mixed_row_code234_index001 :
    MixedNaturalRow directData (234 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 234 1 829 (12,25) 1
  · change directData.mixedMaps[234]!.pairNumbers[1]! = 829
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,25) 0 4 10 10 234
      masks012 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[1]! = 1
    rw [mixed_signs_code234]
    decide
  · exact Or.inl rfl

theorem mixed_row_code234_index002 :
    MixedNaturalRow directData (234 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 234 2 961 (14,23) 1
  · change directData.mixedMaps[234]!.pairNumbers[2]! = 961
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,23) 8 12 2 2 234
      masks014 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[2]! = 1
    rw [mixed_signs_code234]
    decide
  · exact Or.inl rfl

theorem mixed_row_code234_index003 :
    MixedNaturalRow directData (234 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 234 3 897 (13,26) (-1)
  · change directData.mixedMaps[234]!.pairNumbers[3]! = 897
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,26) 8 4 2 10 234
      masks013 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[3]! = (-1)
    rw [mixed_signs_code234]
    decide
  · exact Or.inr rfl

theorem mixed_row_code234_index004 :
    MixedNaturalRow directData (234 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 234 4 1029 (15,24) (-1)
  · change directData.mixedMaps[234]!.pairNumbers[4]! = 1029
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,24) 0 12 10 2 234
      masks015 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[4]! = (-1)
    rw [mixed_signs_code234]
    decide
  · exact Or.inr rfl

theorem mixed_row_code234_index005 :
    MixedNaturalRow directData (234 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 234 5 697 (10,27) (-1)
  · change directData.mixedMaps[234]!.pairNumbers[5]! = 697
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,27) 12 12 6 2 234
      masks010 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[5]! = (-1)
    rw [mixed_signs_code234]
    decide
  · exact Or.inr rfl

theorem mixed_row_code234_index006 :
    MixedNaturalRow directData (234 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 234 6 430 (6,28) (-1)
  · change directData.mixedMaps[234]!.pairNumbers[6]! = 430
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,28) 12 8 6 6 234
      masks006 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[6]! = (-1)
    rw [mixed_signs_code234]
    decide
  · exact Or.inr rfl

theorem mixed_row_code234_index007 :
    MixedNaturalRow directData (234 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 234 7 1555 (23,14) 1
  · change directData.mixedMaps[234]!.pairNumbers[7]! = 1555
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,14) 2 2 8 12 234
      masks023 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[7]! = 1
    rw [mixed_signs_code234]
    decide
  · exact Or.inl rfl

theorem mixed_row_code234_index008 :
    MixedNaturalRow directData (234 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 234 8 1687 (25,12) 1
  · change directData.mixedMaps[234]!.pairNumbers[8]! = 1687
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,12) 10 10 0 4 234
      masks025 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[8]! = 1
    rw [mixed_signs_code234]
    decide
  · exact Or.inl rfl

theorem mixed_row_code234_index009 :
    MixedNaturalRow directData (234 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 234 9 1623 (24,15) (-1)
  · change directData.mixedMaps[234]!.pairNumbers[9]! = 1623
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,15) 10 2 0 12 234
      masks024 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[9]! = (-1)
    rw [mixed_signs_code234]
    decide
  · exact Or.inr rfl

theorem mixed_row_code234_index010 :
    MixedNaturalRow directData (234 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 234 10 1755 (26,13) (-1)
  · change directData.mixedMaps[234]!.pairNumbers[10]! = 1755
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,13) 2 10 8 4 234
      masks026 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[10]! = (-1)
    rw [mixed_signs_code234]
    decide
  · exact Or.inr rfl

theorem mixed_row_code234_index011 :
    MixedNaturalRow directData (234 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 234 11 1945 (29,2) 1
  · change directData.mixedMaps[234]!.pairNumbers[11]! = 1945
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,2) 2 6 8 8 234
      masks029 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[11]! = 1
    rw [mixed_signs_code234]
    decide
  · exact Or.inl rfl

theorem mixed_row_code234_index012 :
    MixedNaturalRow directData (234 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 234 12 1882 (28,6) (-1)
  · change directData.mixedMaps[234]!.pairNumbers[12]! = 1882
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,6) 6 6 12 8 234
      masks028 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[12]! = (-1)
    rw [mixed_signs_code234]
    decide
  · exact Or.inr rfl

theorem mixed_row_code234_index013 :
    MixedNaturalRow directData (234 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 234 13 1819 (27,10) (-1)
  · change directData.mixedMaps[234]!.pairNumbers[13]! = 1819
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,10) 6 2 12 12 234
      masks027 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[13]! = (-1)
    rw [mixed_signs_code234]
    decide
  · exact Or.inr rfl

theorem mixed_row_code234_index014 :
    MixedNaturalRow directData (234 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 234 14 1242 (18,36) (-1)
  · change directData.mixedMaps[234]!.pairNumbers[14]! = 1242
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,36) 10 8 0 6 234
      masks018 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[14]! = (-1)
    rw [mixed_signs_code234]
    decide
  · exact Or.inr rfl

theorem mixed_row_code234_index015 :
    MixedNaturalRow directData (234 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 234 15 1506 (22,32) (-1)
  · change directData.mixedMaps[234]!.pairNumbers[15]! = 1506
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,32) 2 4 8 10 234
      masks022 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[15]! = (-1)
    rw [mixed_signs_code234]
    decide
  · exact Or.inr rfl

theorem mixed_row_code234_index016 :
    MixedNaturalRow directData (234 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 234 16 2166 (32,22) (-1)
  · change directData.mixedMaps[234]!.pairNumbers[16]! = 2166
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,22) 8 10 2 4 234
      masks032 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[16]! = (-1)
    rw [mixed_signs_code234]
    decide
  · exact Or.inr rfl

theorem mixed_row_code234_index017 :
    MixedNaturalRow directData (234 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 234 17 2430 (36,18) (-1)
  · change directData.mixedMaps[234]!.pairNumbers[17]! = 2430
    rw [mixed_numbers_code234]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,18) 0 6 10 8 234
      masks036 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[234]!.signs[17]! = (-1)
    rw [mixed_signs_code234]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code234 :
    ∀ i : Fin ((mixedCoordinates directData).gram 234).dimension,
      MixedRowSound directData (234 : Fin 256) i := by
  apply mixed_rows_of_natural directData 234 18 mixed_dimension_code234
  intro j
  fin_cases j
  · exact mixed_row_code234_index000
  · exact mixed_row_code234_index001
  · exact mixed_row_code234_index002
  · exact mixed_row_code234_index003
  · exact mixed_row_code234_index004
  · exact mixed_row_code234_index005
  · exact mixed_row_code234_index006
  · exact mixed_row_code234_index007
  · exact mixed_row_code234_index008
  · exact mixed_row_code234_index009
  · exact mixed_row_code234_index010
  · exact mixed_row_code234_index011
  · exact mixed_row_code234_index012
  · exact mixed_row_code234_index013
  · exact mixed_row_code234_index014
  · exact mixed_row_code234_index015
  · exact mixed_row_code234_index016
  · exact mixed_row_code234_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
