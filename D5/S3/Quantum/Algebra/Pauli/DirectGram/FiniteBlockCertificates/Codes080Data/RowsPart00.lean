/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart00.holo_row_code080_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code080_index000 :
    HoloNaturalRow directData (80 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 80 0 63 (sortPair 0 63) 1
  · change directData.holoMaps[80]!.pairNumbers[0]! = 63
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 63 (sortPair 0 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 63) 0 0 0 5 80
      masks000 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[0]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index001 :
    HoloNaturalRow directData (80 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 80 1 783 (sortPair 12 57) 1
  · change directData.holoMaps[80]!.pairNumbers[1]! = 783
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 783 (sortPair 12 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 57) 0 4 0 1 80
      masks012 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[1]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index002 :
    HoloNaturalRow directData (80 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 80 2 838 (sortPair 13 58) 1
  · change directData.holoMaps[80]!.pairNumbers[2]! = 838
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 838 (sortPair 13 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 58) 8 4 8 1 80
      masks013 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[2]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index003 :
    HoloNaturalRow directData (80 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 80 3 892 (sortPair 14 59) 1
  · change directData.holoMaps[80]!.pairNumbers[3]! = 892
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 892 (sortPair 14 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 59) 8 12 8 9 80
      masks014 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[3]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index004 :
    HoloNaturalRow directData (80 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 80 4 945 (sortPair 15 60) 1
  · change directData.holoMaps[80]!.pairNumbers[4]! = 945
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 945 (sortPair 15 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 60) 0 12 0 9 80
      masks015 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[4]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index005 :
    HoloNaturalRow directData (80 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 80 5 1285 (sortPair 22 64) 1
  · change directData.holoMaps[80]!.pairNumbers[5]! = 1285
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1285 (sortPair 22 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 64) 2 4 2 1 80
      masks022 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[5]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index006 :
    HoloNaturalRow directData (80 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 80 6 1573 (sortPair 29 65) 1
  · change directData.holoMaps[80]!.pairNumbers[6]! = 1573
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1573 (sortPair 29 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 65) 2 6 2 3 80
      masks029 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[6]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index007 :
    HoloNaturalRow directData (80 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 80 7 1812 (sortPair 36 66) 1
  · change directData.holoMaps[80]!.pairNumbers[7]! = 1812
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1812 (sortPair 36 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 66) 0 6 0 3 80
      masks036 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[7]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index008 :
    HoloNaturalRow directData (80 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 80 8 561 (sortPair 8 61) (-1)
  · change directData.holoMaps[80]!.pairNumbers[8]! = 561
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 561 (sortPair 8 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 61) 4 4 4 1 80
      masks008 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[8]! = (-1)
    rw [holo_signs_code080]
    decide
  · exact Or.inr rfl

theorem holo_row_code080_index009 :
    HoloNaturalRow directData (80 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 80 9 320 (sortPair 4 62) (-1)
  · change directData.holoMaps[80]!.pairNumbers[9]! = 320
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 320 (sortPair 4 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 62) 4 0 4 5 80
      masks004 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[9]! = (-1)
    rw [holo_signs_code080]
    decide
  · exact Or.inr rfl

theorem holo_row_code080_index010 :
    HoloNaturalRow directData (80 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 80 10 1982 (sortPair 43 47) (-1)
  · change directData.holoMaps[80]!.pairNumbers[10]! = 1982
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1982 (sortPair 43 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 47) 1 4 1 1 80
      masks043 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[10]! = (-1)
    rw [holo_signs_code080]
    decide
  · exact Or.inr rfl

theorem holo_row_code080_index011 :
    HoloNaturalRow directData (80 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 80 11 1829 (sortPair 37 53) (-1)
  · change directData.holoMaps[80]!.pairNumbers[11]! = 1829
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1829 (sortPair 37 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 53) 1 0 1 5 80
      masks037 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[11]! = (-1)
    rw [holo_signs_code080]
    decide
  · exact Or.inr rfl

theorem holo_row_code080_index012 :
    HoloNaturalRow directData (80 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 80 12 1938 (sortPair 41 52) 1
  · change directData.holoMaps[80]!.pairNumbers[12]! = 1938
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1938 (sortPair 41 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 52) 5 0 5 5 80
      masks041 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[12]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_row_code080_index013 :
    HoloNaturalRow directData (80 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 80 13 1962 (sortPair 42 51) 1
  · change directData.holoMaps[80]!.pairNumbers[13]! = 1962
    rw [holo_numbers_code080]
    decide
  · exact row_decode_of_list_query directData 1962 (sortPair 42 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 51) 5 4 5 1 80
      masks042 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[80]!.signs[13]! = 1
    rw [holo_signs_code080]
    decide
  · exact Or.inl rfl

theorem holo_rows_code080 :
    ∀ i : Fin ((holoCoordinates directData).gram 80).dimension,
      HoloRowSound directData (80 : Fin 256) i := by
  apply holo_rows_of_natural directData 80 14 holo_dimension_code080
  intro j
  fin_cases j
  · exact holo_row_code080_index000
  · exact holo_row_code080_index001
  · exact holo_row_code080_index002
  · exact holo_row_code080_index003
  · exact holo_row_code080_index004
  · exact holo_row_code080_index005
  · exact holo_row_code080_index006
  · exact holo_row_code080_index007
  · exact holo_row_code080_index008
  · exact holo_row_code080_index009
  · exact holo_row_code080_index010
  · exact holo_row_code080_index011
  · exact holo_row_code080_index012
  · exact holo_row_code080_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code080_index000 :
    MixedNaturalRow directData (80 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 80 0 63 (0,63) 1
  · change directData.mixedMaps[80]!.pairNumbers[0]! = 63
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,63) 0 0 0 5 80
      masks000 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[0]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index001 :
    MixedNaturalRow directData (80 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 80 1 861 (12,57) 1
  · change directData.mixedMaps[80]!.pairNumbers[1]! = 861
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,57) 0 4 0 1 80
      masks012 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[1]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index002 :
    MixedNaturalRow directData (80 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 80 2 929 (13,58) 1
  · change directData.mixedMaps[80]!.pairNumbers[2]! = 929
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,58) 8 4 8 1 80
      masks013 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[2]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index003 :
    MixedNaturalRow directData (80 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 80 3 997 (14,59) 1
  · change directData.mixedMaps[80]!.pairNumbers[3]! = 997
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,59) 8 12 8 9 80
      masks014 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[3]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index004 :
    MixedNaturalRow directData (80 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 80 4 1065 (15,60) 1
  · change directData.mixedMaps[80]!.pairNumbers[4]! = 1065
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,60) 0 12 0 9 80
      masks015 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[4]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index005 :
    MixedNaturalRow directData (80 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 80 5 1538 (22,64) 1
  · change directData.mixedMaps[80]!.pairNumbers[5]! = 1538
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,64) 2 4 2 1 80
      masks022 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[5]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index006 :
    MixedNaturalRow directData (80 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 80 6 2008 (29,65) 1
  · change directData.mixedMaps[80]!.pairNumbers[6]! = 2008
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,65) 2 6 2 3 80
      masks029 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[6]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index007 :
    MixedNaturalRow directData (80 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 80 7 2478 (36,66) 1
  · change directData.mixedMaps[80]!.pairNumbers[7]! = 2478
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,66) 0 6 0 3 80
      masks036 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[7]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index008 :
    MixedNaturalRow directData (80 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 80 8 597 (8,61) (-1)
  · change directData.mixedMaps[80]!.pairNumbers[8]! = 597
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,61) 4 4 4 1 80
      masks008 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[8]! = (-1)
    rw [mixed_signs_code080]
    decide
  · exact Or.inr rfl

theorem mixed_row_code080_index009 :
    MixedNaturalRow directData (80 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 80 9 330 (4,62) (-1)
  · change directData.mixedMaps[80]!.pairNumbers[9]! = 330
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,62) 4 0 4 5 80
      masks004 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[9]! = (-1)
    rw [mixed_signs_code080]
    decide
  · exact Or.inr rfl

theorem mixed_row_code080_index010 :
    MixedNaturalRow directData (80 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 80 10 3831 (57,12) 1
  · change directData.mixedMaps[80]!.pairNumbers[10]! = 3831
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,12) 0 1 0 4 80
      masks057 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[10]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index011 :
    MixedNaturalRow directData (80 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 80 11 3899 (58,13) 1
  · change directData.mixedMaps[80]!.pairNumbers[11]! = 3899
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,13) 8 1 8 4 80
      masks058 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[11]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index012 :
    MixedNaturalRow directData (80 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 80 12 3967 (59,14) 1
  · change directData.mixedMaps[80]!.pairNumbers[12]! = 3967
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,14) 8 9 8 12 80
      masks059 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[12]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index013 :
    MixedNaturalRow directData (80 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 80 13 4035 (60,15) 1
  · change directData.mixedMaps[80]!.pairNumbers[13]! = 4035
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,15) 0 9 0 12 80
      masks060 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[13]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index014 :
    MixedNaturalRow directData (80 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 80 14 4310 (64,22) 1
  · change directData.mixedMaps[80]!.pairNumbers[14]! = 4310
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,22) 2 1 2 4 80
      masks064 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[14]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index015 :
    MixedNaturalRow directData (80 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 80 15 4384 (65,29) 1
  · change directData.mixedMaps[80]!.pairNumbers[15]! = 4384
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,29) 2 3 2 6 80
      masks065 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[15]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index016 :
    MixedNaturalRow directData (80 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 80 16 4458 (66,36) 1
  · change directData.mixedMaps[80]!.pairNumbers[16]! = 4458
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,36) 0 3 0 6 80
      masks066 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[16]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index017 :
    MixedNaturalRow directData (80 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 80 17 4221 (63,0) 1
  · change directData.mixedMaps[80]!.pairNumbers[17]! = 4221
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,0) 0 5 0 0 80
      masks063 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[17]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index018 :
    MixedNaturalRow directData (80 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 80 18 4158 (62,4) (-1)
  · change directData.mixedMaps[80]!.pairNumbers[18]! = 4158
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,4) 4 5 4 0 80
      masks062 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[18]! = (-1)
    rw [mixed_signs_code080]
    decide
  · exact Or.inr rfl

theorem mixed_row_code080_index019 :
    MixedNaturalRow directData (80 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 80 19 4095 (61,8) (-1)
  · change directData.mixedMaps[80]!.pairNumbers[19]! = 4095
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,8) 4 1 4 4 80
      masks061 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[19]! = (-1)
    rw [mixed_signs_code080]
    decide
  · exact Or.inr rfl

theorem mixed_row_code080_index020 :
    MixedNaturalRow directData (80 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 80 20 3192 (47,43) (-1)
  · change directData.mixedMaps[80]!.pairNumbers[20]! = 3192
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,43) 1 1 1 4 80
      masks047 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[20]! = (-1)
    rw [mixed_signs_code080]
    decide
  · exact Or.inr rfl

theorem mixed_row_code080_index021 :
    MixedNaturalRow directData (80 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 80 21 3588 (53,37) (-1)
  · change directData.mixedMaps[80]!.pairNumbers[21]! = 3588
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,37) 1 5 1 0 80
      masks053 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[21]! = (-1)
    rw [mixed_signs_code080]
    decide
  · exact Or.inr rfl

theorem mixed_row_code080_index022 :
    MixedNaturalRow directData (80 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 80 22 3525 (52,41) 1
  · change directData.mixedMaps[80]!.pairNumbers[22]! = 3525
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,41) 5 5 5 0 80
      masks052 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[22]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index023 :
    MixedNaturalRow directData (80 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 80 23 3459 (51,42) 1
  · change directData.mixedMaps[80]!.pairNumbers[23]! = 3459
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,42) 5 1 5 4 80
      masks051 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[23]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index024 :
    MixedNaturalRow directData (80 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 80 24 2532 (37,53) (-1)
  · change directData.mixedMaps[80]!.pairNumbers[24]! = 2532
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,53) 1 0 1 5 80
      masks037 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[24]! = (-1)
    rw [mixed_signs_code080]
    decide
  · exact Or.inr rfl

theorem mixed_row_code080_index025 :
    MixedNaturalRow directData (80 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 80 25 2928 (43,47) (-1)
  · change directData.mixedMaps[80]!.pairNumbers[25]! = 2928
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,47) 1 4 1 1 80
      masks043 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[25]! = (-1)
    rw [mixed_signs_code080]
    decide
  · exact Or.inr rfl

theorem mixed_row_code080_index026 :
    MixedNaturalRow directData (80 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 80 26 2865 (42,51) 1
  · change directData.mixedMaps[80]!.pairNumbers[26]! = 2865
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,51) 5 4 5 1 80
      masks042 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[26]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_row_code080_index027 :
    MixedNaturalRow directData (80 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 80 27 2799 (41,52) 1
  · change directData.mixedMaps[80]!.pairNumbers[27]! = 2799
    rw [mixed_numbers_code080]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,52) 5 0 5 5 80
      masks041 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[80]!.signs[27]! = 1
    rw [mixed_signs_code080]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code080 :
    ∀ i : Fin ((mixedCoordinates directData).gram 80).dimension,
      MixedRowSound directData (80 : Fin 256) i := by
  apply mixed_rows_of_natural directData 80 28 mixed_dimension_code080
  intro j
  fin_cases j
  · exact mixed_row_code080_index000
  · exact mixed_row_code080_index001
  · exact mixed_row_code080_index002
  · exact mixed_row_code080_index003
  · exact mixed_row_code080_index004
  · exact mixed_row_code080_index005
  · exact mixed_row_code080_index006
  · exact mixed_row_code080_index007
  · exact mixed_row_code080_index008
  · exact mixed_row_code080_index009
  · exact mixed_row_code080_index010
  · exact mixed_row_code080_index011
  · exact mixed_row_code080_index012
  · exact mixed_row_code080_index013
  · exact mixed_row_code080_index014
  · exact mixed_row_code080_index015
  · exact mixed_row_code080_index016
  · exact mixed_row_code080_index017
  · exact mixed_row_code080_index018
  · exact mixed_row_code080_index019
  · exact mixed_row_code080_index020
  · exact mixed_row_code080_index021
  · exact mixed_row_code080_index022
  · exact mixed_row_code080_index023
  · exact mixed_row_code080_index024
  · exact mixed_row_code080_index025
  · exact mixed_row_code080_index026
  · exact mixed_row_code080_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
