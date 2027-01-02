/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/RowsPart12.holo_row_code108_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code108_index000 :
    HoloNaturalRow directData (108 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 108 0 101 (sortPair 1 35) 1
  · change directData.holoMaps[108]!.pairNumbers[0]! = 101
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 101 (sortPair 1 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 35) 8 0 4 6 108
      masks001 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[0]! = 1
    rw [holo_signs_code108]
    decide
  · exact Or.inl rfl

theorem holo_row_code108_index001 :
    HoloNaturalRow directData (108 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 108 1 531 (sortPair 8 31) 1
  · change directData.holoMaps[108]!.pairNumbers[1]! = 531
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 531 (sortPair 8 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 31) 4 4 8 2 108
      masks008 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[1]! = 1
    rw [holo_signs_code108]
    decide
  · exact Or.inl rfl

theorem holo_row_code108_index002 :
    HoloNaturalRow directData (108 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 108 2 588 (sortPair 9 30) 1
  · change directData.holoMaps[108]!.pairNumbers[2]! = 588
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 588 (sortPair 9 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 30) 12 4 0 2 108
      masks009 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[2]! = 1
    rw [holo_signs_code108]
    decide
  · exact Or.inl rfl

theorem holo_row_code108_index003 :
    HoloNaturalRow directData (108 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 108 3 648 (sortPair 10 33) 1
  · change directData.holoMaps[108]!.pairNumbers[3]! = 648
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 648 (sortPair 10 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 33) 12 12 0 10 108
      masks010 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[3]! = 1
    rw [holo_signs_code108]
    decide
  · exact Or.inl rfl

theorem holo_row_code108_index004 :
    HoloNaturalRow directData (108 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 108 4 703 (sortPair 11 32) 1
  · change directData.holoMaps[108]!.pairNumbers[4]! = 703
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 703 (sortPair 11 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 32) 4 12 8 10 108
      masks011 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[4]! = 1
    rw [holo_signs_code108]
    decide
  · exact Or.inl rfl

theorem holo_row_code108_index005 :
    HoloNaturalRow directData (108 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 108 5 356 (sortPair 5 36) (-1)
  · change directData.holoMaps[108]!.pairNumbers[5]! = 356
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 356 (sortPair 5 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 36) 12 0 0 6 108
      masks005 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[5]! = (-1)
    rw [holo_signs_code108]
    decide
  · exact Or.inr rfl

theorem holo_row_code108_index006 :
    HoloNaturalRow directData (108 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 108 6 814 (sortPair 13 34) (-1)
  · change directData.holoMaps[108]!.pairNumbers[6]! = 814
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 814 (sortPair 13 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 34) 8 4 4 2 108
      masks013 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[6]! = (-1)
    rw [holo_signs_code108]
    decide
  · exact Or.inr rfl

theorem holo_row_code108_index007 :
    HoloNaturalRow directData (108 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 108 7 1200 (sortPair 21 24) (-1)
  · change directData.holoMaps[108]!.pairNumbers[7]! = 1200
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 1200 (sortPair 21 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 24) 6 4 10 2 108
      masks021 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[7]! = (-1)
    rw [holo_signs_code108]
    decide
  · exact Or.inr rfl

theorem holo_row_code108_index008 :
    HoloNaturalRow directData (108 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 108 8 1014 (sortPair 17 28) (-1)
  · change directData.holoMaps[108]!.pairNumbers[8]! = 1014
    rw [holo_numbers_code108]
    decide
  · exact row_decode_of_list_query directData 1014 (sortPair 17 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 28) 10 0 6 6 108
      masks017 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[108]!.signs[8]! = (-1)
    rw [holo_signs_code108]
    decide
  · exact Or.inr rfl

theorem holo_rows_code108 :
    ∀ i : Fin ((holoCoordinates directData).gram 108).dimension,
      HoloRowSound directData (108 : Fin 256) i := by
  apply holo_rows_of_natural directData 108 9 holo_dimension_code108
  intro j
  fin_cases j
  · exact holo_row_code108_index000
  · exact holo_row_code108_index001
  · exact holo_row_code108_index002
  · exact holo_row_code108_index003
  · exact holo_row_code108_index004
  · exact holo_row_code108_index005
  · exact holo_row_code108_index006
  · exact holo_row_code108_index007
  · exact holo_row_code108_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code108_index000 :
    MixedNaturalRow directData (108 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 108 0 102 (1,35) 1
  · change directData.mixedMaps[108]!.pairNumbers[0]! = 102
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,35) 8 0 4 6 108
      masks001 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[0]! = 1
    rw [mixed_signs_code108]
    decide
  · exact Or.inl rfl

theorem mixed_row_code108_index001 :
    MixedNaturalRow directData (108 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 108 1 567 (8,31) 1
  · change directData.mixedMaps[108]!.pairNumbers[1]! = 567
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,31) 4 4 8 2 108
      masks008 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[1]! = 1
    rw [mixed_signs_code108]
    decide
  · exact Or.inl rfl

theorem mixed_row_code108_index002 :
    MixedNaturalRow directData (108 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 108 2 633 (9,30) 1
  · change directData.mixedMaps[108]!.pairNumbers[2]! = 633
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,30) 12 4 0 2 108
      masks009 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[2]! = 1
    rw [mixed_signs_code108]
    decide
  · exact Or.inl rfl

theorem mixed_row_code108_index003 :
    MixedNaturalRow directData (108 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 108 3 703 (10,33) 1
  · change directData.mixedMaps[108]!.pairNumbers[3]! = 703
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,33) 12 12 0 10 108
      masks010 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[3]! = 1
    rw [mixed_signs_code108]
    decide
  · exact Or.inl rfl

theorem mixed_row_code108_index004 :
    MixedNaturalRow directData (108 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 108 4 769 (11,32) 1
  · change directData.mixedMaps[108]!.pairNumbers[4]! = 769
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,32) 4 12 8 10 108
      masks011 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[4]! = 1
    rw [mixed_signs_code108]
    decide
  · exact Or.inl rfl

theorem mixed_row_code108_index005 :
    MixedNaturalRow directData (108 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 108 5 371 (5,36) (-1)
  · change directData.mixedMaps[108]!.pairNumbers[5]! = 371
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,36) 12 0 0 6 108
      masks005 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[5]! = (-1)
    rw [mixed_signs_code108]
    decide
  · exact Or.inr rfl

theorem mixed_row_code108_index006 :
    MixedNaturalRow directData (108 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 108 6 905 (13,34) (-1)
  · change directData.mixedMaps[108]!.pairNumbers[6]! = 905
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,34) 8 4 4 2 108
      masks013 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[6]! = (-1)
    rw [mixed_signs_code108]
    decide
  · exact Or.inr rfl

theorem mixed_row_code108_index007 :
    MixedNaturalRow directData (108 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 108 7 2019 (30,9) 1
  · change directData.mixedMaps[108]!.pairNumbers[7]! = 2019
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,9) 0 2 12 4 108
      masks030 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[7]! = 1
    rw [mixed_signs_code108]
    decide
  · exact Or.inl rfl

theorem mixed_row_code108_index008 :
    MixedNaturalRow directData (108 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 108 8 2085 (31,8) 1
  · change directData.mixedMaps[108]!.pairNumbers[8]! = 2085
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,8) 8 2 4 4 108
      masks031 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[8]! = 1
    rw [mixed_signs_code108]
    decide
  · exact Or.inl rfl

theorem mixed_row_code108_index009 :
    MixedNaturalRow directData (108 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 108 9 2155 (32,11) 1
  · change directData.mixedMaps[108]!.pairNumbers[9]! = 2155
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,11) 8 10 4 12 108
      masks032 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[9]! = 1
    rw [mixed_signs_code108]
    decide
  · exact Or.inl rfl

theorem mixed_row_code108_index010 :
    MixedNaturalRow directData (108 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 108 10 2221 (33,10) 1
  · change directData.mixedMaps[108]!.pairNumbers[10]! = 2221
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,10) 0 10 12 12 108
      masks033 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[10]! = 1
    rw [mixed_signs_code108]
    decide
  · exact Or.inl rfl

theorem mixed_row_code108_index011 :
    MixedNaturalRow directData (108 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 108 11 2346 (35,1) 1
  · change directData.mixedMaps[108]!.pairNumbers[11]! = 2346
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,1) 4 6 8 0 108
      masks035 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[11]! = 1
    rw [mixed_signs_code108]
    decide
  · exact Or.inl rfl

theorem mixed_row_code108_index012 :
    MixedNaturalRow directData (108 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 108 12 2291 (34,13) (-1)
  · change directData.mixedMaps[108]!.pairNumbers[12]! = 2291
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,13) 4 2 8 4 108
      masks034 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[12]! = (-1)
    rw [mixed_signs_code108]
    decide
  · exact Or.inr rfl

theorem mixed_row_code108_index013 :
    MixedNaturalRow directData (108 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 108 13 2417 (36,5) (-1)
  · change directData.mixedMaps[108]!.pairNumbers[13]! = 2417
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,5) 0 6 12 0 108
      masks036 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[13]! = (-1)
    rw [mixed_signs_code108]
    decide
  · exact Or.inr rfl

theorem mixed_row_code108_index014 :
    MixedNaturalRow directData (108 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 108 14 1629 (24,21) (-1)
  · change directData.mixedMaps[108]!.pairNumbers[14]! = 1629
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,21) 10 2 6 4 108
      masks024 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[14]! = (-1)
    rw [mixed_signs_code108]
    decide
  · exact Or.inr rfl

theorem mixed_row_code108_index015 :
    MixedNaturalRow directData (108 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 108 15 1893 (28,17) (-1)
  · change directData.mixedMaps[108]!.pairNumbers[15]! = 1893
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,17) 6 6 10 0 108
      masks028 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[15]! = (-1)
    rw [mixed_signs_code108]
    decide
  · exact Or.inr rfl

theorem mixed_row_code108_index016 :
    MixedNaturalRow directData (108 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 108 16 1167 (17,28) (-1)
  · change directData.mixedMaps[108]!.pairNumbers[16]! = 1167
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,28) 10 0 6 6 108
      masks017 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[16]! = (-1)
    rw [mixed_signs_code108]
    decide
  · exact Or.inr rfl

theorem mixed_row_code108_index017 :
    MixedNaturalRow directData (108 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 108 17 1431 (21,24) (-1)
  · change directData.mixedMaps[108]!.pairNumbers[17]! = 1431
    rw [mixed_numbers_code108]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,24) 6 4 10 2 108
      masks021 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[108]!.signs[17]! = (-1)
    rw [mixed_signs_code108]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code108 :
    ∀ i : Fin ((mixedCoordinates directData).gram 108).dimension,
      MixedRowSound directData (108 : Fin 256) i := by
  apply mixed_rows_of_natural directData 108 18 mixed_dimension_code108
  intro j
  fin_cases j
  · exact mixed_row_code108_index000
  · exact mixed_row_code108_index001
  · exact mixed_row_code108_index002
  · exact mixed_row_code108_index003
  · exact mixed_row_code108_index004
  · exact mixed_row_code108_index005
  · exact mixed_row_code108_index006
  · exact mixed_row_code108_index007
  · exact mixed_row_code108_index008
  · exact mixed_row_code108_index009
  · exact mixed_row_code108_index010
  · exact mixed_row_code108_index011
  · exact mixed_row_code108_index012
  · exact mixed_row_code108_index013
  · exact mixed_row_code108_index014
  · exact mixed_row_code108_index015
  · exact mixed_row_code108_index016
  · exact mixed_row_code108_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
