/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart02.holo_row_code194_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code194_index000 :
    HoloNaturalRow directData (194 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 194 0 217 (sortPair 3 22) 1
  · change directData.holoMaps[194]!.pairNumbers[0]! = 217
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 217 (sortPair 3 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 22) 0 8 2 4 194
      masks003 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[0]! = 1
    rw [holo_signs_code194]
    decide
  · exact Or.inl rfl

theorem holo_row_code194_index001 :
    HoloNaturalRow directData (194 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 194 1 745 (sortPair 12 19) 1
  · change directData.holoMaps[194]!.pairNumbers[1]! = 745
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 745 (sortPair 12 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 19) 0 4 2 8 194
      masks012 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[1]! = 1
    rw [holo_signs_code194]
    decide
  · exact Or.inl rfl

theorem holo_row_code194_index002 :
    HoloNaturalRow directData (194 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 194 2 901 (sortPair 15 16) 1
  · change directData.holoMaps[194]!.pairNumbers[2]! = 901
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 901 (sortPair 15 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 16) 0 12 2 0 194
      masks015 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[2]! = 1
    rw [holo_signs_code194]
    decide
  · exact Or.inl rfl

theorem holo_row_code194_index003 :
    HoloNaturalRow directData (194 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 194 3 850 (sortPair 14 17) (-1)
  · change directData.holoMaps[194]!.pairNumbers[3]! = 850
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 850 (sortPair 14 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 17) 8 12 10 0 194
      masks014 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[3]! = (-1)
    rw [holo_signs_code194]
    decide
  · exact Or.inr rfl

theorem holo_row_code194_index004 :
    HoloNaturalRow directData (194 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 194 4 798 (sortPair 13 18) (-1)
  · change directData.holoMaps[194]!.pairNumbers[4]! = 798
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 798 (sortPair 13 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 18) 8 4 10 8 194
      masks013 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[4]! = (-1)
    rw [holo_signs_code194]
    decide
  · exact Or.inr rfl

theorem holo_row_code194_index005 :
    HoloNaturalRow directData (194 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 194 5 691 (sortPair 11 20) (-1)
  · change directData.holoMaps[194]!.pairNumbers[5]! = 691
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 691 (sortPair 11 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 20) 4 12 6 0 194
      masks011 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[5]! = (-1)
    rw [holo_signs_code194]
    decide
  · exact Or.inr rfl

theorem holo_row_code194_index006 :
    HoloNaturalRow directData (194 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 194 6 462 (sortPair 7 21) (-1)
  · change directData.holoMaps[194]!.pairNumbers[6]! = 462
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 462 (sortPair 7 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 21) 4 8 6 4 194
      masks007 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[6]! = (-1)
    rw [holo_signs_code194]
    decide
  · exact Or.inr rfl

theorem holo_row_code194_index007 :
    HoloNaturalRow directData (194 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 194 7 1427 (sortPair 26 36) 1
  · change directData.holoMaps[194]!.pairNumbers[7]! = 1427
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 1427 (sortPair 26 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 36) 2 10 0 6 194
      masks026 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[7]! = 1
    rw [holo_signs_code194]
    decide
  · exact Or.inl rfl

theorem holo_row_code194_index008 :
    HoloNaturalRow directData (194 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 194 8 1541 (sortPair 29 33) 1
  · change directData.holoMaps[194]!.pairNumbers[8]! = 1541
    rw [holo_numbers_code194]
    decide
  · exact row_decode_of_list_query directData 1541 (sortPair 29 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 33) 2 6 0 10 194
      masks029 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[194]!.signs[8]! = 1
    rw [holo_signs_code194]
    decide
  · exact Or.inl rfl

theorem holo_rows_code194 :
    ∀ i : Fin ((holoCoordinates directData).gram 194).dimension,
      HoloRowSound directData (194 : Fin 256) i := by
  apply holo_rows_of_natural directData 194 9 holo_dimension_code194
  intro j
  fin_cases j
  · exact holo_row_code194_index000
  · exact holo_row_code194_index001
  · exact holo_row_code194_index002
  · exact holo_row_code194_index003
  · exact holo_row_code194_index004
  · exact holo_row_code194_index005
  · exact holo_row_code194_index006
  · exact holo_row_code194_index007
  · exact holo_row_code194_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code194_index000 :
    MixedNaturalRow directData (194 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 194 0 223 (3,22) 1
  · change directData.mixedMaps[194]!.pairNumbers[0]! = 223
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,22) 0 8 2 4 194
      masks003 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[0]! = 1
    rw [mixed_signs_code194]
    decide
  · exact Or.inl rfl

theorem mixed_row_code194_index001 :
    MixedNaturalRow directData (194 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 194 1 823 (12,19) 1
  · change directData.mixedMaps[194]!.pairNumbers[1]! = 823
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,19) 0 4 2 8 194
      masks012 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[1]! = 1
    rw [mixed_signs_code194]
    decide
  · exact Or.inl rfl

theorem mixed_row_code194_index002 :
    MixedNaturalRow directData (194 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 194 2 1021 (15,16) 1
  · change directData.mixedMaps[194]!.pairNumbers[2]! = 1021
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,16) 0 12 2 0 194
      masks015 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[2]! = 1
    rw [mixed_signs_code194]
    decide
  · exact Or.inl rfl

theorem mixed_row_code194_index003 :
    MixedNaturalRow directData (194 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 194 3 955 (14,17) (-1)
  · change directData.mixedMaps[194]!.pairNumbers[3]! = 955
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,17) 8 12 10 0 194
      masks014 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[3]! = (-1)
    rw [mixed_signs_code194]
    decide
  · exact Or.inr rfl

theorem mixed_row_code194_index004 :
    MixedNaturalRow directData (194 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 194 4 889 (13,18) (-1)
  · change directData.mixedMaps[194]!.pairNumbers[4]! = 889
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,18) 8 4 10 8 194
      masks013 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[4]! = (-1)
    rw [mixed_signs_code194]
    decide
  · exact Or.inr rfl

theorem mixed_row_code194_index005 :
    MixedNaturalRow directData (194 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 194 5 757 (11,20) (-1)
  · change directData.mixedMaps[194]!.pairNumbers[5]! = 757
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,20) 4 12 6 0 194
      masks011 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[5]! = (-1)
    rw [mixed_signs_code194]
    decide
  · exact Or.inr rfl

theorem mixed_row_code194_index006 :
    MixedNaturalRow directData (194 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 194 6 490 (7,21) (-1)
  · change directData.mixedMaps[194]!.pairNumbers[6]! = 490
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,21) 4 8 6 4 194
      masks007 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[6]! = (-1)
    rw [mixed_signs_code194]
    decide
  · exact Or.inr rfl

theorem mixed_row_code194_index007 :
    MixedNaturalRow directData (194 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 194 7 1087 (16,15) 1
  · change directData.mixedMaps[194]!.pairNumbers[7]! = 1087
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,15) 2 0 0 12 194
      masks016 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[7]! = 1
    rw [mixed_signs_code194]
    decide
  · exact Or.inl rfl

theorem mixed_row_code194_index008 :
    MixedNaturalRow directData (194 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 194 8 1285 (19,12) 1
  · change directData.mixedMaps[194]!.pairNumbers[8]! = 1285
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,12) 2 8 0 4 194
      masks019 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[8]! = 1
    rw [mixed_signs_code194]
    decide
  · exact Or.inl rfl

theorem mixed_row_code194_index009 :
    MixedNaturalRow directData (194 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 194 9 1219 (18,13) (-1)
  · change directData.mixedMaps[194]!.pairNumbers[9]! = 1219
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,13) 10 8 8 4 194
      masks018 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[9]! = (-1)
    rw [mixed_signs_code194]
    decide
  · exact Or.inr rfl

theorem mixed_row_code194_index010 :
    MixedNaturalRow directData (194 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 194 10 1153 (17,14) (-1)
  · change directData.mixedMaps[194]!.pairNumbers[10]! = 1153
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,14) 10 0 8 12 194
      masks017 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[10]! = (-1)
    rw [mixed_signs_code194]
    decide
  · exact Or.inr rfl

theorem mixed_row_code194_index011 :
    MixedNaturalRow directData (194 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 194 11 1477 (22,3) 1
  · change directData.mixedMaps[194]!.pairNumbers[11]! = 1477
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,3) 2 4 0 8 194
      masks022 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[11]! = 1
    rw [mixed_signs_code194]
    decide
  · exact Or.inl rfl

theorem mixed_row_code194_index012 :
    MixedNaturalRow directData (194 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 194 12 1414 (21,7) (-1)
  · change directData.mixedMaps[194]!.pairNumbers[12]! = 1414
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,7) 6 4 4 8 194
      masks021 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[12]! = (-1)
    rw [mixed_signs_code194]
    decide
  · exact Or.inr rfl

theorem mixed_row_code194_index013 :
    MixedNaturalRow directData (194 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 194 13 1351 (20,11) (-1)
  · change directData.mixedMaps[194]!.pairNumbers[13]! = 1351
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,11) 6 0 4 12 194
      masks020 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[13]! = (-1)
    rw [mixed_signs_code194]
    decide
  · exact Or.inr rfl

theorem mixed_row_code194_index014 :
    MixedNaturalRow directData (194 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 194 14 1778 (26,36) 1
  · change directData.mixedMaps[194]!.pairNumbers[14]! = 1778
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,36) 2 10 0 6 194
      masks026 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[14]! = 1
    rw [mixed_signs_code194]
    decide
  · exact Or.inl rfl

theorem mixed_row_code194_index015 :
    MixedNaturalRow directData (194 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 194 15 1976 (29,33) 1
  · change directData.mixedMaps[194]!.pairNumbers[15]! = 1976
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,33) 2 6 0 10 194
      masks029 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[15]! = 1
    rw [mixed_signs_code194]
    decide
  · exact Or.inl rfl

theorem mixed_row_code194_index016 :
    MixedNaturalRow directData (194 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 194 16 2240 (33,29) 1
  · change directData.mixedMaps[194]!.pairNumbers[16]! = 2240
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,29) 0 10 2 6 194
      masks033 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[16]! = 1
    rw [mixed_signs_code194]
    decide
  · exact Or.inl rfl

theorem mixed_row_code194_index017 :
    MixedNaturalRow directData (194 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 194 17 2438 (36,26) 1
  · change directData.mixedMaps[194]!.pairNumbers[17]! = 2438
    rw [mixed_numbers_code194]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,26) 0 6 2 10 194
      masks036 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[194]!.signs[17]! = 1
    rw [mixed_signs_code194]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code194 :
    ∀ i : Fin ((mixedCoordinates directData).gram 194).dimension,
      MixedRowSound directData (194 : Fin 256) i := by
  apply mixed_rows_of_natural directData 194 18 mixed_dimension_code194
  intro j
  fin_cases j
  · exact mixed_row_code194_index000
  · exact mixed_row_code194_index001
  · exact mixed_row_code194_index002
  · exact mixed_row_code194_index003
  · exact mixed_row_code194_index004
  · exact mixed_row_code194_index005
  · exact mixed_row_code194_index006
  · exact mixed_row_code194_index007
  · exact mixed_row_code194_index008
  · exact mixed_row_code194_index009
  · exact mixed_row_code194_index010
  · exact mixed_row_code194_index011
  · exact mixed_row_code194_index012
  · exact mixed_row_code194_index013
  · exact mixed_row_code194_index014
  · exact mixed_row_code194_index015
  · exact mixed_row_code194_index016
  · exact mixed_row_code194_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
