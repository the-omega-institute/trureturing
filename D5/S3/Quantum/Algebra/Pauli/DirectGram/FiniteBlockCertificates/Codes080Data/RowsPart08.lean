/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart08.holo_row_code088_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code088_index000 :
    HoloNaturalRow directData (88 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 88 0 129 (sortPair 1 63) 1
  · change directData.holoMaps[88]!.pairNumbers[0]! = 129
    rw [holo_numbers_code088]
    decide
  · exact row_decode_of_list_query directData 129 (sortPair 1 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 63) 8 0 0 5 88
      masks001 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[88]!.signs[0]! = 1
    rw [holo_signs_code088]
    decide
  · exact Or.inl rfl

theorem holo_row_code088_index001 :
    HoloNaturalRow directData (88 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 88 1 784 (sortPair 12 58) 1
  · change directData.holoMaps[88]!.pairNumbers[1]! = 784
    rw [holo_numbers_code088]
    decide
  · exact row_decode_of_list_query directData 784 (sortPair 12 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 58) 0 4 8 1 88
      masks012 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[88]!.signs[1]! = 1
    rw [holo_signs_code088]
    decide
  · exact Or.inl rfl

theorem holo_row_code088_index002 :
    HoloNaturalRow directData (88 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 88 2 837 (sortPair 13 57) 1
  · change directData.holoMaps[88]!.pairNumbers[2]! = 837
    rw [holo_numbers_code088]
    decide
  · exact row_decode_of_list_query directData 837 (sortPair 13 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 57) 8 4 0 1 88
      masks013 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[88]!.signs[2]! = 1
    rw [holo_signs_code088]
    decide
  · exact Or.inl rfl

theorem holo_row_code088_index003 :
    HoloNaturalRow directData (88 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 88 3 893 (sortPair 14 60) 1
  · change directData.holoMaps[88]!.pairNumbers[3]! = 893
    rw [holo_numbers_code088]
    decide
  · exact row_decode_of_list_query directData 893 (sortPair 14 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 60) 8 12 0 9 88
      masks014 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[88]!.signs[3]! = 1
    rw [holo_signs_code088]
    decide
  · exact Or.inl rfl

theorem holo_row_code088_index004 :
    HoloNaturalRow directData (88 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 88 4 944 (sortPair 15 59) 1
  · change directData.holoMaps[88]!.pairNumbers[4]! = 944
    rw [holo_numbers_code088]
    decide
  · exact row_decode_of_list_query directData 944 (sortPair 15 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 59) 0 12 8 9 88
      masks015 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[88]!.signs[4]! = 1
    rw [holo_signs_code088]
    decide
  · exact Or.inl rfl

theorem holo_row_code088_index005 :
    HoloNaturalRow directData (88 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 88 5 619 (sortPair 9 61) (-1)
  · change directData.holoMaps[88]!.pairNumbers[5]! = 619
    rw [holo_numbers_code088]
    decide
  · exact row_decode_of_list_query directData 619 (sortPair 9 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 61) 12 4 4 1 88
      masks009 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[88]!.signs[5]! = (-1)
    rw [holo_signs_code088]
    decide
  · exact Or.inr rfl

theorem holo_row_code088_index006 :
    HoloNaturalRow directData (88 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 88 6 382 (sortPair 5 62) (-1)
  · change directData.holoMaps[88]!.pairNumbers[6]! = 382
    rw [holo_numbers_code088]
    decide
  · exact row_decode_of_list_query directData 382 (sortPair 5 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 62) 12 0 4 5 88
      masks005 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[88]!.signs[6]! = (-1)
    rw [holo_signs_code088]
    decide
  · exact Or.inr rfl

theorem holo_row_code088_index007 :
    HoloNaturalRow directData (88 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 88 7 1983 (sortPair 43 48) (-1)
  · change directData.holoMaps[88]!.pairNumbers[7]! = 1983
    rw [holo_numbers_code088]
    decide
  · exact row_decode_of_list_query directData 1983 (sortPair 43 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 48) 1 4 9 1 88
      masks043 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[88]!.signs[7]! = (-1)
    rw [holo_signs_code088]
    decide
  · exact Or.inr rfl

theorem holo_row_code088_index008 :
    HoloNaturalRow directData (88 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 88 8 1858 (sortPair 38 53) (-1)
  · change directData.holoMaps[88]!.pairNumbers[8]! = 1858
    rw [holo_numbers_code088]
    decide
  · exact row_decode_of_list_query directData 1858 (sortPair 38 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 53) 9 0 1 5 88
      masks038 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[88]!.signs[8]! = (-1)
    rw [holo_signs_code088]
    decide
  · exact Or.inr rfl

theorem holo_rows_code088 :
    ∀ i : Fin ((holoCoordinates directData).gram 88).dimension,
      HoloRowSound directData (88 : Fin 256) i := by
  apply holo_rows_of_natural directData 88 9 holo_dimension_code088
  intro j
  fin_cases j
  · exact holo_row_code088_index000
  · exact holo_row_code088_index001
  · exact holo_row_code088_index002
  · exact holo_row_code088_index003
  · exact holo_row_code088_index004
  · exact holo_row_code088_index005
  · exact holo_row_code088_index006
  · exact holo_row_code088_index007
  · exact holo_row_code088_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code088_index000 :
    MixedNaturalRow directData (88 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 88 0 130 (1,63) 1
  · change directData.mixedMaps[88]!.pairNumbers[0]! = 130
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,63) 8 0 0 5 88
      masks001 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[0]! = 1
    rw [mixed_signs_code088]
    decide
  · exact Or.inl rfl

theorem mixed_row_code088_index001 :
    MixedNaturalRow directData (88 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 88 1 862 (12,58) 1
  · change directData.mixedMaps[88]!.pairNumbers[1]! = 862
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,58) 0 4 8 1 88
      masks012 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[1]! = 1
    rw [mixed_signs_code088]
    decide
  · exact Or.inl rfl

theorem mixed_row_code088_index002 :
    MixedNaturalRow directData (88 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 88 2 928 (13,57) 1
  · change directData.mixedMaps[88]!.pairNumbers[2]! = 928
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,57) 8 4 0 1 88
      masks013 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[2]! = 1
    rw [mixed_signs_code088]
    decide
  · exact Or.inl rfl

theorem mixed_row_code088_index003 :
    MixedNaturalRow directData (88 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 88 3 998 (14,60) 1
  · change directData.mixedMaps[88]!.pairNumbers[3]! = 998
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,60) 8 12 0 9 88
      masks014 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[3]! = 1
    rw [mixed_signs_code088]
    decide
  · exact Or.inl rfl

theorem mixed_row_code088_index004 :
    MixedNaturalRow directData (88 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 88 4 1064 (15,59) 1
  · change directData.mixedMaps[88]!.pairNumbers[4]! = 1064
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,59) 0 12 8 9 88
      masks015 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[4]! = 1
    rw [mixed_signs_code088]
    decide
  · exact Or.inl rfl

theorem mixed_row_code088_index005 :
    MixedNaturalRow directData (88 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 88 5 664 (9,61) (-1)
  · change directData.mixedMaps[88]!.pairNumbers[5]! = 664
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,61) 12 4 4 1 88
      masks009 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[5]! = (-1)
    rw [mixed_signs_code088]
    decide
  · exact Or.inr rfl

theorem mixed_row_code088_index006 :
    MixedNaturalRow directData (88 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 88 6 397 (5,62) (-1)
  · change directData.mixedMaps[88]!.pairNumbers[6]! = 397
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,62) 12 0 4 5 88
      masks005 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[6]! = (-1)
    rw [mixed_signs_code088]
    decide
  · exact Or.inr rfl

theorem mixed_row_code088_index007 :
    MixedNaturalRow directData (88 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 88 7 3832 (57,13) 1
  · change directData.mixedMaps[88]!.pairNumbers[7]! = 3832
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,13) 0 1 8 4 88
      masks057 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[7]! = 1
    rw [mixed_signs_code088]
    decide
  · exact Or.inl rfl

theorem mixed_row_code088_index008 :
    MixedNaturalRow directData (88 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 88 8 3898 (58,12) 1
  · change directData.mixedMaps[88]!.pairNumbers[8]! = 3898
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,12) 8 1 0 4 88
      masks058 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[8]! = 1
    rw [mixed_signs_code088]
    decide
  · exact Or.inl rfl

theorem mixed_row_code088_index009 :
    MixedNaturalRow directData (88 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 88 9 3968 (59,15) 1
  · change directData.mixedMaps[88]!.pairNumbers[9]! = 3968
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,15) 8 9 0 12 88
      masks059 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[9]! = 1
    rw [mixed_signs_code088]
    decide
  · exact Or.inl rfl

theorem mixed_row_code088_index010 :
    MixedNaturalRow directData (88 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 88 10 4034 (60,14) 1
  · change directData.mixedMaps[88]!.pairNumbers[10]! = 4034
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,14) 0 9 8 12 88
      masks060 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[10]! = 1
    rw [mixed_signs_code088]
    decide
  · exact Or.inl rfl

theorem mixed_row_code088_index011 :
    MixedNaturalRow directData (88 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 88 11 4222 (63,1) 1
  · change directData.mixedMaps[88]!.pairNumbers[11]! = 4222
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,1) 0 5 8 0 88
      masks063 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[11]! = 1
    rw [mixed_signs_code088]
    decide
  · exact Or.inl rfl

theorem mixed_row_code088_index012 :
    MixedNaturalRow directData (88 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 88 12 4159 (62,5) (-1)
  · change directData.mixedMaps[88]!.pairNumbers[12]! = 4159
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,5) 4 5 12 0 88
      masks062 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[12]! = (-1)
    rw [mixed_signs_code088]
    decide
  · exact Or.inr rfl

theorem mixed_row_code088_index013 :
    MixedNaturalRow directData (88 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 88 13 4096 (61,9) (-1)
  · change directData.mixedMaps[88]!.pairNumbers[13]! = 4096
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,9) 4 1 12 4 88
      masks061 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[13]! = (-1)
    rw [mixed_signs_code088]
    decide
  · exact Or.inr rfl

theorem mixed_row_code088_index014 :
    MixedNaturalRow directData (88 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 88 14 3259 (48,43) (-1)
  · change directData.mixedMaps[88]!.pairNumbers[14]! = 3259
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,43) 9 1 1 4 88
      masks048 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[14]! = (-1)
    rw [mixed_signs_code088]
    decide
  · exact Or.inr rfl

theorem mixed_row_code088_index015 :
    MixedNaturalRow directData (88 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 88 15 3589 (53,38) (-1)
  · change directData.mixedMaps[88]!.pairNumbers[15]! = 3589
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,38) 1 5 9 0 88
      masks053 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[15]! = (-1)
    rw [mixed_signs_code088]
    decide
  · exact Or.inr rfl

theorem mixed_row_code088_index016 :
    MixedNaturalRow directData (88 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 88 16 2599 (38,53) (-1)
  · change directData.mixedMaps[88]!.pairNumbers[16]! = 2599
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,53) 9 0 1 5 88
      masks038 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[16]! = (-1)
    rw [mixed_signs_code088]
    decide
  · exact Or.inr rfl

theorem mixed_row_code088_index017 :
    MixedNaturalRow directData (88 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 88 17 2929 (43,48) (-1)
  · change directData.mixedMaps[88]!.pairNumbers[17]! = 2929
    rw [mixed_numbers_code088]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,48) 1 4 9 1 88
      masks043 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[88]!.signs[17]! = (-1)
    rw [mixed_signs_code088]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code088 :
    ∀ i : Fin ((mixedCoordinates directData).gram 88).dimension,
      MixedRowSound directData (88 : Fin 256) i := by
  apply mixed_rows_of_natural directData 88 18 mixed_dimension_code088
  intro j
  fin_cases j
  · exact mixed_row_code088_index000
  · exact mixed_row_code088_index001
  · exact mixed_row_code088_index002
  · exact mixed_row_code088_index003
  · exact mixed_row_code088_index004
  · exact mixed_row_code088_index005
  · exact mixed_row_code088_index006
  · exact mixed_row_code088_index007
  · exact mixed_row_code088_index008
  · exact mixed_row_code088_index009
  · exact mixed_row_code088_index010
  · exact mixed_row_code088_index011
  · exact mixed_row_code088_index012
  · exact mixed_row_code088_index013
  · exact mixed_row_code088_index014
  · exact mixed_row_code088_index015
  · exact mixed_row_code088_index016
  · exact mixed_row_code088_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
