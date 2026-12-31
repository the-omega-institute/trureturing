/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart08.holo_row_code056_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code056_index000 :
    HoloNaturalRow directData (56 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 56 0 132 (sortPair 1 66) 1
  · change directData.holoMaps[56]!.pairNumbers[0]! = 132
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 132 (sortPair 1 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 66) 8 0 0 3 56
      masks001 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[0]! = 1
    rw [holo_signs_code056]
    decide
  · exact Or.inl rfl

theorem holo_row_code056_index001 :
    HoloNaturalRow directData (56 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 56 1 1603 (sortPair 30 58) 1
  · change directData.holoMaps[56]!.pairNumbers[1]! = 1603
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1603 (sortPair 30 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 58) 0 2 8 1 56
      masks030 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[1]! = 1
    rw [holo_signs_code056]
    decide
  · exact Or.inl rfl

theorem holo_row_code056_index002 :
    HoloNaturalRow directData (56 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 56 2 1638 (sortPair 31 57) 1
  · change directData.holoMaps[56]!.pairNumbers[2]! = 1638
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1638 (sortPair 31 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 57) 8 2 0 1 56
      masks031 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[2]! = 1
    rw [holo_signs_code056]
    decide
  · exact Or.inl rfl

theorem holo_row_code056_index003 :
    HoloNaturalRow directData (56 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 56 3 1676 (sortPair 32 60) 1
  · change directData.holoMaps[56]!.pairNumbers[3]! = 1676
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1676 (sortPair 32 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 60) 8 10 0 9 56
      masks032 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[3]! = 1
    rw [holo_signs_code056]
    decide
  · exact Or.inl rfl

theorem holo_row_code056_index004 :
    HoloNaturalRow directData (56 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 56 4 1709 (sortPair 33 59) 1
  · change directData.holoMaps[56]!.pairNumbers[4]! = 1709
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1709 (sortPair 33 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 59) 0 10 8 9 56
      masks033 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[4]! = 1
    rw [holo_signs_code056]
    decide
  · exact Or.inl rfl

theorem holo_row_code056_index005 :
    HoloNaturalRow directData (56 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 56 5 1372 (sortPair 24 64) (-1)
  · change directData.holoMaps[56]!.pairNumbers[5]! = 1372
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1372 (sortPair 24 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 64) 10 2 2 1 56
      masks024 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[5]! = (-1)
    rw [holo_signs_code056]
    decide
  · exact Or.inr rfl

theorem holo_row_code056_index006 :
    HoloNaturalRow directData (56 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 56 6 1051 (sortPair 17 65) (-1)
  · change directData.holoMaps[56]!.pairNumbers[6]! = 1051
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1051 (sortPair 17 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 65) 10 0 2 3 56
      masks017 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[6]! = (-1)
    rw [holo_signs_code056]
    decide
  · exact Or.inr rfl

theorem holo_row_code056_index007 :
    HoloNaturalRow directData (56 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 56 7 2049 (sortPair 46 48) (-1)
  · change directData.holoMaps[56]!.pairNumbers[7]! = 2049
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 2049 (sortPair 46 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 48) 1 2 9 1 56
      masks046 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[7]! = (-1)
    rw [holo_signs_code056]
    decide
  · exact Or.inr rfl

theorem holo_row_code056_index008 :
    HoloNaturalRow directData (56 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 56 8 1861 (sortPair 38 56) (-1)
  · change directData.holoMaps[56]!.pairNumbers[8]! = 1861
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1861 (sortPair 38 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 56) 9 0 1 3 56
      masks038 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[8]! = (-1)
    rw [holo_signs_code056]
    decide
  · exact Or.inr rfl

theorem holo_rows_code056 :
    ∀ i : Fin ((holoCoordinates directData).gram 56).dimension,
      HoloRowSound directData (56 : Fin 256) i := by
  apply holo_rows_of_natural directData 56 9 holo_dimension_code056
  intro j
  fin_cases j
  · exact holo_row_code056_index000
  · exact holo_row_code056_index001
  · exact holo_row_code056_index002
  · exact holo_row_code056_index003
  · exact holo_row_code056_index004
  · exact holo_row_code056_index005
  · exact holo_row_code056_index006
  · exact holo_row_code056_index007
  · exact holo_row_code056_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code056_index000 :
    MixedNaturalRow directData (56 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 56 0 133 (1,66) 1
  · change directData.mixedMaps[56]!.pairNumbers[0]! = 133
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,66) 8 0 0 3 56
      masks001 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[0]! = 1
    rw [mixed_signs_code056]
    decide
  · exact Or.inl rfl

theorem mixed_row_code056_index001 :
    MixedNaturalRow directData (56 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 56 1 2068 (30,58) 1
  · change directData.mixedMaps[56]!.pairNumbers[1]! = 2068
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,58) 0 2 8 1 56
      masks030 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[1]! = 1
    rw [mixed_signs_code056]
    decide
  · exact Or.inl rfl

theorem mixed_row_code056_index002 :
    MixedNaturalRow directData (56 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 56 2 2134 (31,57) 1
  · change directData.mixedMaps[56]!.pairNumbers[2]! = 2134
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,57) 8 2 0 1 56
      masks031 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[2]! = 1
    rw [mixed_signs_code056]
    decide
  · exact Or.inl rfl

theorem mixed_row_code056_index003 :
    MixedNaturalRow directData (56 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 56 3 2204 (32,60) 1
  · change directData.mixedMaps[56]!.pairNumbers[3]! = 2204
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,60) 8 10 0 9 56
      masks032 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[3]! = 1
    rw [mixed_signs_code056]
    decide
  · exact Or.inl rfl

theorem mixed_row_code056_index004 :
    MixedNaturalRow directData (56 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 56 4 2270 (33,59) 1
  · change directData.mixedMaps[56]!.pairNumbers[4]! = 2270
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,59) 0 10 8 9 56
      masks033 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[4]! = 1
    rw [mixed_signs_code056]
    decide
  · exact Or.inl rfl

theorem mixed_row_code056_index005 :
    MixedNaturalRow directData (56 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 56 5 1672 (24,64) (-1)
  · change directData.mixedMaps[56]!.pairNumbers[5]! = 1672
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,64) 10 2 2 1 56
      masks024 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[5]! = (-1)
    rw [mixed_signs_code056]
    decide
  · exact Or.inr rfl

theorem mixed_row_code056_index006 :
    MixedNaturalRow directData (56 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 56 6 1204 (17,65) (-1)
  · change directData.mixedMaps[56]!.pairNumbers[6]! = 1204
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,65) 10 0 2 3 56
      masks017 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[6]! = (-1)
    rw [mixed_signs_code056]
    decide
  · exact Or.inr rfl

theorem mixed_row_code056_index007 :
    MixedNaturalRow directData (56 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 56 7 3850 (57,31) 1
  · change directData.mixedMaps[56]!.pairNumbers[7]! = 3850
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,31) 0 1 8 2 56
      masks057 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[7]! = 1
    rw [mixed_signs_code056]
    decide
  · exact Or.inl rfl

theorem mixed_row_code056_index008 :
    MixedNaturalRow directData (56 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 56 8 3916 (58,30) 1
  · change directData.mixedMaps[56]!.pairNumbers[8]! = 3916
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,30) 8 1 0 2 56
      masks058 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[8]! = 1
    rw [mixed_signs_code056]
    decide
  · exact Or.inl rfl

theorem mixed_row_code056_index009 :
    MixedNaturalRow directData (56 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 56 9 3986 (59,33) 1
  · change directData.mixedMaps[56]!.pairNumbers[9]! = 3986
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,33) 8 9 0 10 56
      masks059 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[9]! = 1
    rw [mixed_signs_code056]
    decide
  · exact Or.inl rfl

theorem mixed_row_code056_index010 :
    MixedNaturalRow directData (56 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 56 10 4052 (60,32) 1
  · change directData.mixedMaps[56]!.pairNumbers[10]! = 4052
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,32) 0 9 8 10 56
      masks060 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[10]! = 1
    rw [mixed_signs_code056]
    decide
  · exact Or.inl rfl

theorem mixed_row_code056_index011 :
    MixedNaturalRow directData (56 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 56 11 4423 (66,1) 1
  · change directData.mixedMaps[56]!.pairNumbers[11]! = 4423
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,1) 0 3 8 0 56
      masks066 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[11]! = 1
    rw [mixed_signs_code056]
    decide
  · exact Or.inl rfl

theorem mixed_row_code056_index012 :
    MixedNaturalRow directData (56 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 56 12 4372 (65,17) (-1)
  · change directData.mixedMaps[56]!.pairNumbers[12]! = 4372
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,17) 2 3 10 0 56
      masks065 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[12]! = (-1)
    rw [mixed_signs_code056]
    decide
  · exact Or.inr rfl

theorem mixed_row_code056_index013 :
    MixedNaturalRow directData (56 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 56 13 4312 (64,24) (-1)
  · change directData.mixedMaps[56]!.pairNumbers[13]! = 4312
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,24) 2 1 10 2 56
      masks064 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[13]! = (-1)
    rw [mixed_signs_code056]
    decide
  · exact Or.inr rfl

theorem mixed_row_code056_index014 :
    MixedNaturalRow directData (56 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 56 14 3262 (48,46) (-1)
  · change directData.mixedMaps[56]!.pairNumbers[14]! = 3262
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,46) 9 1 1 2 56
      masks048 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[14]! = (-1)
    rw [mixed_signs_code056]
    decide
  · exact Or.inr rfl

theorem mixed_row_code056_index015 :
    MixedNaturalRow directData (56 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 56 15 3790 (56,38) (-1)
  · change directData.mixedMaps[56]!.pairNumbers[15]! = 3790
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,38) 1 3 9 0 56
      masks056 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[15]! = (-1)
    rw [mixed_signs_code056]
    decide
  · exact Or.inr rfl

theorem mixed_row_code056_index016 :
    MixedNaturalRow directData (56 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 56 16 2602 (38,56) (-1)
  · change directData.mixedMaps[56]!.pairNumbers[16]! = 2602
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,56) 9 0 1 3 56
      masks038 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[16]! = (-1)
    rw [mixed_signs_code056]
    decide
  · exact Or.inr rfl

theorem mixed_row_code056_index017 :
    MixedNaturalRow directData (56 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 56 17 3130 (46,48) (-1)
  · change directData.mixedMaps[56]!.pairNumbers[17]! = 3130
    rw [mixed_numbers_code056]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,48) 1 2 9 1 56
      masks046 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[56]!.signs[17]! = (-1)
    rw [mixed_signs_code056]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code056 :
    ∀ i : Fin ((mixedCoordinates directData).gram 56).dimension,
      MixedRowSound directData (56 : Fin 256) i := by
  apply mixed_rows_of_natural directData 56 18 mixed_dimension_code056
  intro j
  fin_cases j
  · exact mixed_row_code056_index000
  · exact mixed_row_code056_index001
  · exact mixed_row_code056_index002
  · exact mixed_row_code056_index003
  · exact mixed_row_code056_index004
  · exact mixed_row_code056_index005
  · exact mixed_row_code056_index006
  · exact mixed_row_code056_index007
  · exact mixed_row_code056_index008
  · exact mixed_row_code056_index009
  · exact mixed_row_code056_index010
  · exact mixed_row_code056_index011
  · exact mixed_row_code056_index012
  · exact mixed_row_code056_index013
  · exact mixed_row_code056_index014
  · exact mixed_row_code056_index015
  · exact mixed_row_code056_index016
  · exact mixed_row_code056_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
