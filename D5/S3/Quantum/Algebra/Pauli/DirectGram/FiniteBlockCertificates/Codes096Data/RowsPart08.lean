/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart08.holo_row_code104_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code104_index000 :
    HoloNaturalRow directData (104 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 104 0 102 (sortPair 1 36) 1
  · change directData.holoMaps[104]!.pairNumbers[0]! = 102
    rw [holo_numbers_code104]
    decide
  · exact row_decode_of_list_query directData 102 (sortPair 1 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 36) 8 0 0 6 104
      masks001 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[104]!.signs[0]! = 1
    rw [holo_signs_code104]
    decide
  · exact Or.inl rfl

theorem holo_row_code104_index001 :
    HoloNaturalRow directData (104 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 104 1 757 (sortPair 12 31) 1
  · change directData.holoMaps[104]!.pairNumbers[1]! = 757
    rw [holo_numbers_code104]
    decide
  · exact row_decode_of_list_query directData 757 (sortPair 12 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 31) 0 4 8 2 104
      masks012 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[104]!.signs[1]! = 1
    rw [holo_signs_code104]
    decide
  · exact Or.inl rfl

theorem holo_row_code104_index002 :
    HoloNaturalRow directData (104 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 104 2 810 (sortPair 13 30) 1
  · change directData.holoMaps[104]!.pairNumbers[2]! = 810
    rw [holo_numbers_code104]
    decide
  · exact row_decode_of_list_query directData 810 (sortPair 13 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 30) 8 4 0 2 104
      masks013 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[104]!.signs[2]! = 1
    rw [holo_signs_code104]
    decide
  · exact Or.inl rfl

theorem holo_row_code104_index003 :
    HoloNaturalRow directData (104 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 104 3 866 (sortPair 14 33) 1
  · change directData.holoMaps[104]!.pairNumbers[3]! = 866
    rw [holo_numbers_code104]
    decide
  · exact row_decode_of_list_query directData 866 (sortPair 14 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 33) 8 12 0 10 104
      masks014 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[104]!.signs[3]! = 1
    rw [holo_signs_code104]
    decide
  · exact Or.inl rfl

theorem holo_row_code104_index004 :
    HoloNaturalRow directData (104 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 104 4 917 (sortPair 15 32) 1
  · change directData.holoMaps[104]!.pairNumbers[4]! = 917
    rw [holo_numbers_code104]
    decide
  · exact row_decode_of_list_query directData 917 (sortPair 15 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 32) 0 12 8 10 104
      masks015 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[104]!.signs[4]! = 1
    rw [holo_signs_code104]
    decide
  · exact Or.inl rfl

theorem holo_row_code104_index005 :
    HoloNaturalRow directData (104 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 104 5 592 (sortPair 9 34) (-1)
  · change directData.holoMaps[104]!.pairNumbers[5]! = 592
    rw [holo_numbers_code104]
    decide
  · exact row_decode_of_list_query directData 592 (sortPair 9 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 34) 12 4 4 2 104
      masks009 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[104]!.signs[5]! = (-1)
    rw [holo_signs_code104]
    decide
  · exact Or.inr rfl

theorem holo_row_code104_index006 :
    HoloNaturalRow directData (104 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 104 6 355 (sortPair 5 35) (-1)
  · change directData.holoMaps[104]!.pairNumbers[6]! = 355
    rw [holo_numbers_code104]
    decide
  · exact row_decode_of_list_query directData 355 (sortPair 5 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 35) 12 0 4 6 104
      masks005 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[104]!.signs[6]! = (-1)
    rw [holo_signs_code104]
    decide
  · exact Or.inr rfl

theorem holo_row_code104_index007 :
    HoloNaturalRow directData (104 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 104 7 1245 (sortPair 22 24) (-1)
  · change directData.holoMaps[104]!.pairNumbers[7]! = 1245
    rw [holo_numbers_code104]
    decide
  · exact row_decode_of_list_query directData 1245 (sortPair 22 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 24) 2 4 10 2 104
      masks022 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[104]!.signs[7]! = (-1)
    rw [holo_signs_code104]
    decide
  · exact Or.inr rfl

theorem holo_row_code104_index008 :
    HoloNaturalRow directData (104 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 104 8 1015 (sortPair 17 29) (-1)
  · change directData.holoMaps[104]!.pairNumbers[8]! = 1015
    rw [holo_numbers_code104]
    decide
  · exact row_decode_of_list_query directData 1015 (sortPair 17 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 29) 10 0 2 6 104
      masks017 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[104]!.signs[8]! = (-1)
    rw [holo_signs_code104]
    decide
  · exact Or.inr rfl

theorem holo_rows_code104 :
    ∀ i : Fin ((holoCoordinates directData).gram 104).dimension,
      HoloRowSound directData (104 : Fin 256) i := by
  apply holo_rows_of_natural directData 104 9 holo_dimension_code104
  intro j
  fin_cases j
  · exact holo_row_code104_index000
  · exact holo_row_code104_index001
  · exact holo_row_code104_index002
  · exact holo_row_code104_index003
  · exact holo_row_code104_index004
  · exact holo_row_code104_index005
  · exact holo_row_code104_index006
  · exact holo_row_code104_index007
  · exact holo_row_code104_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code104_index000 :
    MixedNaturalRow directData (104 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 104 0 103 (1,36) 1
  · change directData.mixedMaps[104]!.pairNumbers[0]! = 103
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,36) 8 0 0 6 104
      masks001 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[0]! = 1
    rw [mixed_signs_code104]
    decide
  · exact Or.inl rfl

theorem mixed_row_code104_index001 :
    MixedNaturalRow directData (104 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 104 1 835 (12,31) 1
  · change directData.mixedMaps[104]!.pairNumbers[1]! = 835
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,31) 0 4 8 2 104
      masks012 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[1]! = 1
    rw [mixed_signs_code104]
    decide
  · exact Or.inl rfl

theorem mixed_row_code104_index002 :
    MixedNaturalRow directData (104 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 104 2 901 (13,30) 1
  · change directData.mixedMaps[104]!.pairNumbers[2]! = 901
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,30) 8 4 0 2 104
      masks013 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[2]! = 1
    rw [mixed_signs_code104]
    decide
  · exact Or.inl rfl

theorem mixed_row_code104_index003 :
    MixedNaturalRow directData (104 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 104 3 971 (14,33) 1
  · change directData.mixedMaps[104]!.pairNumbers[3]! = 971
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,33) 8 12 0 10 104
      masks014 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[3]! = 1
    rw [mixed_signs_code104]
    decide
  · exact Or.inl rfl

theorem mixed_row_code104_index004 :
    MixedNaturalRow directData (104 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 104 4 1037 (15,32) 1
  · change directData.mixedMaps[104]!.pairNumbers[4]! = 1037
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,32) 0 12 8 10 104
      masks015 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[4]! = 1
    rw [mixed_signs_code104]
    decide
  · exact Or.inl rfl

theorem mixed_row_code104_index005 :
    MixedNaturalRow directData (104 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 104 5 637 (9,34) (-1)
  · change directData.mixedMaps[104]!.pairNumbers[5]! = 637
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,34) 12 4 4 2 104
      masks009 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[5]! = (-1)
    rw [mixed_signs_code104]
    decide
  · exact Or.inr rfl

theorem mixed_row_code104_index006 :
    MixedNaturalRow directData (104 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 104 6 370 (5,35) (-1)
  · change directData.mixedMaps[104]!.pairNumbers[6]! = 370
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,35) 12 0 4 6 104
      masks005 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[6]! = (-1)
    rw [mixed_signs_code104]
    decide
  · exact Or.inr rfl

theorem mixed_row_code104_index007 :
    MixedNaturalRow directData (104 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 104 7 2023 (30,13) 1
  · change directData.mixedMaps[104]!.pairNumbers[7]! = 2023
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,13) 0 2 8 4 104
      masks030 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[7]! = 1
    rw [mixed_signs_code104]
    decide
  · exact Or.inl rfl

theorem mixed_row_code104_index008 :
    MixedNaturalRow directData (104 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 104 8 2089 (31,12) 1
  · change directData.mixedMaps[104]!.pairNumbers[8]! = 2089
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,12) 8 2 0 4 104
      masks031 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[8]! = 1
    rw [mixed_signs_code104]
    decide
  · exact Or.inl rfl

theorem mixed_row_code104_index009 :
    MixedNaturalRow directData (104 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 104 9 2159 (32,15) 1
  · change directData.mixedMaps[104]!.pairNumbers[9]! = 2159
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,15) 8 10 0 12 104
      masks032 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[9]! = 1
    rw [mixed_signs_code104]
    decide
  · exact Or.inl rfl

theorem mixed_row_code104_index010 :
    MixedNaturalRow directData (104 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 104 10 2225 (33,14) 1
  · change directData.mixedMaps[104]!.pairNumbers[10]! = 2225
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,14) 0 10 8 12 104
      masks033 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[10]! = 1
    rw [mixed_signs_code104]
    decide
  · exact Or.inl rfl

theorem mixed_row_code104_index011 :
    MixedNaturalRow directData (104 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 104 11 2413 (36,1) 1
  · change directData.mixedMaps[104]!.pairNumbers[11]! = 2413
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,1) 0 6 8 0 104
      masks036 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[11]! = 1
    rw [mixed_signs_code104]
    decide
  · exact Or.inl rfl

theorem mixed_row_code104_index012 :
    MixedNaturalRow directData (104 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 104 12 2350 (35,5) (-1)
  · change directData.mixedMaps[104]!.pairNumbers[12]! = 2350
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,5) 4 6 12 0 104
      masks035 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[12]! = (-1)
    rw [mixed_signs_code104]
    decide
  · exact Or.inr rfl

theorem mixed_row_code104_index013 :
    MixedNaturalRow directData (104 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 104 13 2287 (34,9) (-1)
  · change directData.mixedMaps[104]!.pairNumbers[13]! = 2287
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,9) 4 2 12 4 104
      masks034 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[13]! = (-1)
    rw [mixed_signs_code104]
    decide
  · exact Or.inr rfl

theorem mixed_row_code104_index014 :
    MixedNaturalRow directData (104 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 104 14 1630 (24,22) (-1)
  · change directData.mixedMaps[104]!.pairNumbers[14]! = 1630
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,22) 10 2 2 4 104
      masks024 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[14]! = (-1)
    rw [mixed_signs_code104]
    decide
  · exact Or.inr rfl

theorem mixed_row_code104_index015 :
    MixedNaturalRow directData (104 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 104 15 1960 (29,17) (-1)
  · change directData.mixedMaps[104]!.pairNumbers[15]! = 1960
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,17) 2 6 10 0 104
      masks029 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[15]! = (-1)
    rw [mixed_signs_code104]
    decide
  · exact Or.inr rfl

theorem mixed_row_code104_index016 :
    MixedNaturalRow directData (104 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 104 16 1168 (17,29) (-1)
  · change directData.mixedMaps[104]!.pairNumbers[16]! = 1168
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,29) 10 0 2 6 104
      masks017 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[16]! = (-1)
    rw [mixed_signs_code104]
    decide
  · exact Or.inr rfl

theorem mixed_row_code104_index017 :
    MixedNaturalRow directData (104 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 104 17 1498 (22,24) (-1)
  · change directData.mixedMaps[104]!.pairNumbers[17]! = 1498
    rw [mixed_numbers_code104]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,24) 2 4 10 2 104
      masks022 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[104]!.signs[17]! = (-1)
    rw [mixed_signs_code104]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code104 :
    ∀ i : Fin ((mixedCoordinates directData).gram 104).dimension,
      MixedRowSound directData (104 : Fin 256) i := by
  apply mixed_rows_of_natural directData 104 18 mixed_dimension_code104
  intro j
  fin_cases j
  · exact mixed_row_code104_index000
  · exact mixed_row_code104_index001
  · exact mixed_row_code104_index002
  · exact mixed_row_code104_index003
  · exact mixed_row_code104_index004
  · exact mixed_row_code104_index005
  · exact mixed_row_code104_index006
  · exact mixed_row_code104_index007
  · exact mixed_row_code104_index008
  · exact mixed_row_code104_index009
  · exact mixed_row_code104_index010
  · exact mixed_row_code104_index011
  · exact mixed_row_code104_index012
  · exact mixed_row_code104_index013
  · exact mixed_row_code104_index014
  · exact mixed_row_code104_index015
  · exact mixed_row_code104_index016
  · exact mixed_row_code104_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
