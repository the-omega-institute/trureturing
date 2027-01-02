/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart12.holo_row_code078_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code078_index000 :
    HoloNaturalRow directData (78 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 78 0 87 (sortPair 1 21) 1
  · change directData.holoMaps[78]!.pairNumbers[0]! = 87
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 87 (sortPair 1 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 21) 8 0 6 4 78
      masks001 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[0]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_row_code078_index001 :
    HoloNaturalRow directData (78 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 78 1 517 (sortPair 8 17) 1
  · change directData.holoMaps[78]!.pairNumbers[1]! = 517
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 517 (sortPair 8 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 17) 4 4 10 0 78
      masks008 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[1]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_row_code078_index002 :
    HoloNaturalRow directData (78 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 78 2 574 (sortPair 9 16) 1
  · change directData.holoMaps[78]!.pairNumbers[2]! = 574
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 574 (sortPair 9 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 16) 12 4 2 0 78
      masks009 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[2]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_row_code078_index003 :
    HoloNaturalRow directData (78 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 78 3 634 (sortPair 10 19) 1
  · change directData.holoMaps[78]!.pairNumbers[3]! = 634
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 634 (sortPair 10 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 19) 12 12 2 8 78
      masks010 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[3]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_row_code078_index004 :
    HoloNaturalRow directData (78 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 78 4 689 (sortPair 11 18) 1
  · change directData.holoMaps[78]!.pairNumbers[4]! = 689
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 689 (sortPair 11 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 18) 4 12 10 8 78
      masks011 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[4]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_row_code078_index005 :
    HoloNaturalRow directData (78 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 78 5 342 (sortPair 5 22) (-1)
  · change directData.holoMaps[78]!.pairNumbers[5]! = 342
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 342 (sortPair 5 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 22) 12 0 2 4 78
      masks005 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[5]! = (-1)
    rw [holo_signs_code078]
    decide
  · exact Or.inr rfl

theorem holo_row_code078_index006 :
    HoloNaturalRow directData (78 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 78 6 800 (sortPair 13 20) (-1)
  · change directData.holoMaps[78]!.pairNumbers[6]! = 800
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 800 (sortPair 13 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 20) 8 4 6 0 78
      masks013 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[6]! = (-1)
    rw [holo_signs_code078]
    decide
  · exact Or.inr rfl

theorem holo_row_code078_index007 :
    HoloNaturalRow directData (78 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 78 7 1343 (sortPair 24 35) 1
  · change directData.holoMaps[78]!.pairNumbers[7]! = 1343
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 1343 (sortPair 24 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 35) 10 2 4 6 78
      masks024 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[7]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_row_code078_index008 :
    HoloNaturalRow directData (78 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 78 8 1501 (sortPair 28 31) 1
  · change directData.holoMaps[78]!.pairNumbers[8]! = 1501
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 1501 (sortPair 28 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 31) 6 6 8 2 78
      masks028 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[8]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_rows_code078 :
    ∀ i : Fin ((holoCoordinates directData).gram 78).dimension,
      HoloRowSound directData (78 : Fin 256) i := by
  apply holo_rows_of_natural directData 78 9 holo_dimension_code078
  intro j
  fin_cases j
  · exact holo_row_code078_index000
  · exact holo_row_code078_index001
  · exact holo_row_code078_index002
  · exact holo_row_code078_index003
  · exact holo_row_code078_index004
  · exact holo_row_code078_index005
  · exact holo_row_code078_index006
  · exact holo_row_code078_index007
  · exact holo_row_code078_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code078_index000 :
    MixedNaturalRow directData (78 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 78 0 88 (1,21) 1
  · change directData.mixedMaps[78]!.pairNumbers[0]! = 88
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,21) 8 0 6 4 78
      masks001 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[0]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index001 :
    MixedNaturalRow directData (78 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 78 1 553 (8,17) 1
  · change directData.mixedMaps[78]!.pairNumbers[1]! = 553
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,17) 4 4 10 0 78
      masks008 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[1]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index002 :
    MixedNaturalRow directData (78 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 78 2 619 (9,16) 1
  · change directData.mixedMaps[78]!.pairNumbers[2]! = 619
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,16) 12 4 2 0 78
      masks009 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[2]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index003 :
    MixedNaturalRow directData (78 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 78 3 689 (10,19) 1
  · change directData.mixedMaps[78]!.pairNumbers[3]! = 689
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,19) 12 12 2 8 78
      masks010 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[3]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index004 :
    MixedNaturalRow directData (78 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 78 4 755 (11,18) 1
  · change directData.mixedMaps[78]!.pairNumbers[4]! = 755
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,18) 4 12 10 8 78
      masks011 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[4]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index005 :
    MixedNaturalRow directData (78 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 78 5 357 (5,22) (-1)
  · change directData.mixedMaps[78]!.pairNumbers[5]! = 357
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,22) 12 0 2 4 78
      masks005 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[5]! = (-1)
    rw [mixed_signs_code078]
    decide
  · exact Or.inr rfl

theorem mixed_row_code078_index006 :
    MixedNaturalRow directData (78 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 78 6 891 (13,20) (-1)
  · change directData.mixedMaps[78]!.pairNumbers[6]! = 891
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,20) 8 4 6 0 78
      masks013 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[6]! = (-1)
    rw [mixed_signs_code078]
    decide
  · exact Or.inr rfl

theorem mixed_row_code078_index007 :
    MixedNaturalRow directData (78 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 78 7 1081 (16,9) 1
  · change directData.mixedMaps[78]!.pairNumbers[7]! = 1081
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,9) 2 0 12 4 78
      masks016 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[7]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index008 :
    MixedNaturalRow directData (78 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 78 8 1147 (17,8) 1
  · change directData.mixedMaps[78]!.pairNumbers[8]! = 1147
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,8) 10 0 4 4 78
      masks017 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[8]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index009 :
    MixedNaturalRow directData (78 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 78 9 1217 (18,11) 1
  · change directData.mixedMaps[78]!.pairNumbers[9]! = 1217
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,11) 10 8 4 12 78
      masks018 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[9]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index010 :
    MixedNaturalRow directData (78 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 78 10 1283 (19,10) 1
  · change directData.mixedMaps[78]!.pairNumbers[10]! = 1283
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,10) 2 8 12 12 78
      masks019 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[10]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index011 :
    MixedNaturalRow directData (78 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 78 11 1408 (21,1) 1
  · change directData.mixedMaps[78]!.pairNumbers[11]! = 1408
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,1) 6 4 8 0 78
      masks021 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[11]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index012 :
    MixedNaturalRow directData (78 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 78 12 1353 (20,13) (-1)
  · change directData.mixedMaps[78]!.pairNumbers[12]! = 1353
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,13) 6 0 8 4 78
      masks020 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[12]! = (-1)
    rw [mixed_signs_code078]
    decide
  · exact Or.inr rfl

theorem mixed_row_code078_index013 :
    MixedNaturalRow directData (78 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 78 13 1479 (22,5) (-1)
  · change directData.mixedMaps[78]!.pairNumbers[13]! = 1479
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,5) 2 4 12 0 78
      masks022 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[13]! = (-1)
    rw [mixed_signs_code078]
    decide
  · exact Or.inr rfl

theorem mixed_row_code078_index014 :
    MixedNaturalRow directData (78 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 78 14 1643 (24,35) 1
  · change directData.mixedMaps[78]!.pairNumbers[14]! = 1643
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,35) 10 2 4 6 78
      masks024 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[14]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index015 :
    MixedNaturalRow directData (78 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 78 15 1907 (28,31) 1
  · change directData.mixedMaps[78]!.pairNumbers[15]! = 1907
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,31) 6 6 8 2 78
      masks028 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[15]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index016 :
    MixedNaturalRow directData (78 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 78 16 2105 (31,28) 1
  · change directData.mixedMaps[78]!.pairNumbers[16]! = 2105
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,28) 8 2 6 6 78
      masks031 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[16]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_row_code078_index017 :
    MixedNaturalRow directData (78 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 78 17 2369 (35,24) 1
  · change directData.mixedMaps[78]!.pairNumbers[17]! = 2369
    rw [mixed_numbers_code078]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,24) 4 6 10 2 78
      masks035 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[78]!.signs[17]! = 1
    rw [mixed_signs_code078]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code078 :
    ∀ i : Fin ((mixedCoordinates directData).gram 78).dimension,
      MixedRowSound directData (78 : Fin 256) i := by
  apply mixed_rows_of_natural directData 78 18 mixed_dimension_code078
  intro j
  fin_cases j
  · exact mixed_row_code078_index000
  · exact mixed_row_code078_index001
  · exact mixed_row_code078_index002
  · exact mixed_row_code078_index003
  · exact mixed_row_code078_index004
  · exact mixed_row_code078_index005
  · exact mixed_row_code078_index006
  · exact mixed_row_code078_index007
  · exact mixed_row_code078_index008
  · exact mixed_row_code078_index009
  · exact mixed_row_code078_index010
  · exact mixed_row_code078_index011
  · exact mixed_row_code078_index012
  · exact mixed_row_code078_index013
  · exact mixed_row_code078_index014
  · exact mixed_row_code078_index015
  · exact mixed_row_code078_index016
  · exact mixed_row_code078_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
