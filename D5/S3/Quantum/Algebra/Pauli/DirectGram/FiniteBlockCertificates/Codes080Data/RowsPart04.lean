/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart04
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart04.holo_row_code084_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code084_index000 :
    HoloNaturalRow directData (84 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 84 0 62 (sortPair 0 62) 1
  · change directData.holoMaps[84]!.pairNumbers[0]! = 62
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 62 (sortPair 0 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 62) 0 0 4 5 84
      masks000 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[0]! = 1
    rw [holo_signs_code084]
    decide
  · exact Or.inl rfl

theorem holo_row_code084_index001 :
    HoloNaturalRow directData (84 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 84 1 557 (sortPair 8 57) 1
  · change directData.holoMaps[84]!.pairNumbers[1]! = 557
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 557 (sortPair 8 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 57) 4 4 0 1 84
      masks008 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[1]! = 1
    rw [holo_signs_code084]
    decide
  · exact Or.inl rfl

theorem holo_row_code084_index002 :
    HoloNaturalRow directData (84 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 84 2 616 (sortPair 9 58) 1
  · change directData.holoMaps[84]!.pairNumbers[2]! = 616
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 616 (sortPair 9 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 58) 12 4 8 1 84
      masks009 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[2]! = 1
    rw [holo_signs_code084]
    decide
  · exact Or.inl rfl

theorem holo_row_code084_index003 :
    HoloNaturalRow directData (84 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 84 3 674 (sortPair 10 59) 1
  · change directData.holoMaps[84]!.pairNumbers[3]! = 674
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 674 (sortPair 10 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 59) 12 12 8 9 84
      masks010 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[3]! = 1
    rw [holo_signs_code084]
    decide
  · exact Or.inl rfl

theorem holo_row_code084_index004 :
    HoloNaturalRow directData (84 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 84 4 731 (sortPair 11 60) 1
  · change directData.holoMaps[84]!.pairNumbers[4]! = 731
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 731 (sortPair 11 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 60) 4 12 0 9 84
      masks011 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[4]! = 1
    rw [holo_signs_code084]
    decide
  · exact Or.inl rfl

theorem holo_row_code084_index005 :
    HoloNaturalRow directData (84 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 84 5 1240 (sortPair 21 64) 1
  · change directData.holoMaps[84]!.pairNumbers[5]! = 1240
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 1240 (sortPair 21 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 64) 6 4 2 1 84
      masks021 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[5]! = 1
    rw [holo_signs_code084]
    decide
  · exact Or.inl rfl

theorem holo_row_code084_index006 :
    HoloNaturalRow directData (84 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 84 6 1535 (sortPair 28 65) 1
  · change directData.holoMaps[84]!.pairNumbers[6]! = 1535
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 1535 (sortPair 28 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 65) 6 6 2 3 84
      masks028 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[6]! = 1
    rw [holo_signs_code084]
    decide
  · exact Or.inl rfl

theorem holo_row_code084_index007 :
    HoloNaturalRow directData (84 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 84 7 1781 (sortPair 35 66) 1
  · change directData.holoMaps[84]!.pairNumbers[7]! = 1781
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 1781 (sortPair 35 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 66) 4 6 0 3 84
      masks035 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[7]! = 1
    rw [holo_signs_code084]
    decide
  · exact Or.inl rfl

theorem holo_row_code084_index008 :
    HoloNaturalRow directData (84 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 84 8 321 (sortPair 4 63) (-1)
  · change directData.holoMaps[84]!.pairNumbers[8]! = 321
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 321 (sortPair 4 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 63) 4 0 0 5 84
      masks004 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[8]! = (-1)
    rw [holo_signs_code084]
    decide
  · exact Or.inr rfl

theorem holo_row_code084_index009 :
    HoloNaturalRow directData (84 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 84 9 787 (sortPair 12 61) (-1)
  · change directData.holoMaps[84]!.pairNumbers[9]! = 787
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 787 (sortPair 12 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 61) 0 4 4 1 84
      masks012 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[9]! = (-1)
    rw [holo_signs_code084]
    decide
  · exact Or.inr rfl

theorem holo_row_code084_index010 :
    HoloNaturalRow directData (84 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 84 10 1958 (sortPair 42 47) (-1)
  · change directData.holoMaps[84]!.pairNumbers[10]! = 1958
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 1958 (sortPair 42 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 47) 5 4 1 1 84
      masks042 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[10]! = (-1)
    rw [holo_signs_code084]
    decide
  · exact Or.inr rfl

theorem holo_row_code084_index011 :
    HoloNaturalRow directData (84 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 84 11 1828 (sortPair 37 52) (-1)
  · change directData.holoMaps[84]!.pairNumbers[11]! = 1828
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 1828 (sortPair 37 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 52) 1 0 5 5 84
      masks037 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[11]! = (-1)
    rw [holo_signs_code084]
    decide
  · exact Or.inr rfl

theorem holo_row_code084_index012 :
    HoloNaturalRow directData (84 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 84 12 1986 (sortPair 43 51) 1
  · change directData.holoMaps[84]!.pairNumbers[12]! = 1986
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 1986 (sortPair 43 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 51) 1 4 5 1 84
      masks043 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[12]! = 1
    rw [holo_signs_code084]
    decide
  · exact Or.inl rfl

theorem holo_row_code084_index013 :
    HoloNaturalRow directData (84 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 84 13 1939 (sortPair 41 53) 1
  · change directData.holoMaps[84]!.pairNumbers[13]! = 1939
    rw [holo_numbers_code084]
    decide
  · exact row_decode_of_list_query directData 1939 (sortPair 41 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 53) 5 0 1 5 84
      masks041 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[84]!.signs[13]! = 1
    rw [holo_signs_code084]
    decide
  · exact Or.inl rfl

theorem holo_rows_code084 :
    ∀ i : Fin ((holoCoordinates directData).gram 84).dimension,
      HoloRowSound directData (84 : Fin 256) i := by
  apply holo_rows_of_natural directData 84 14 holo_dimension_code084
  intro j
  fin_cases j
  · exact holo_row_code084_index000
  · exact holo_row_code084_index001
  · exact holo_row_code084_index002
  · exact holo_row_code084_index003
  · exact holo_row_code084_index004
  · exact holo_row_code084_index005
  · exact holo_row_code084_index006
  · exact holo_row_code084_index007
  · exact holo_row_code084_index008
  · exact holo_row_code084_index009
  · exact holo_row_code084_index010
  · exact holo_row_code084_index011
  · exact holo_row_code084_index012
  · exact holo_row_code084_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code084_index000 :
    MixedNaturalRow directData (84 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 84 0 62 (0,62) 1
  · change directData.mixedMaps[84]!.pairNumbers[0]! = 62
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,62) 0 0 4 5 84
      masks000 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[0]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index001 :
    MixedNaturalRow directData (84 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 84 1 593 (8,57) 1
  · change directData.mixedMaps[84]!.pairNumbers[1]! = 593
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,57) 4 4 0 1 84
      masks008 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[1]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index002 :
    MixedNaturalRow directData (84 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 84 2 661 (9,58) 1
  · change directData.mixedMaps[84]!.pairNumbers[2]! = 661
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,58) 12 4 8 1 84
      masks009 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[2]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index003 :
    MixedNaturalRow directData (84 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 84 3 729 (10,59) 1
  · change directData.mixedMaps[84]!.pairNumbers[3]! = 729
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,59) 12 12 8 9 84
      masks010 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[3]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index004 :
    MixedNaturalRow directData (84 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 84 4 797 (11,60) 1
  · change directData.mixedMaps[84]!.pairNumbers[4]! = 797
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,60) 4 12 0 9 84
      masks011 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[4]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index005 :
    MixedNaturalRow directData (84 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 84 5 1471 (21,64) 1
  · change directData.mixedMaps[84]!.pairNumbers[5]! = 1471
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,64) 6 4 2 1 84
      masks021 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[5]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index006 :
    MixedNaturalRow directData (84 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 84 6 1941 (28,65) 1
  · change directData.mixedMaps[84]!.pairNumbers[6]! = 1941
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,65) 6 6 2 3 84
      masks028 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[6]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index007 :
    MixedNaturalRow directData (84 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 84 7 2411 (35,66) 1
  · change directData.mixedMaps[84]!.pairNumbers[7]! = 2411
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,66) 4 6 0 3 84
      masks035 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[7]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index008 :
    MixedNaturalRow directData (84 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 84 8 331 (4,63) (-1)
  · change directData.mixedMaps[84]!.pairNumbers[8]! = 331
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,63) 4 0 0 5 84
      masks004 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[8]! = (-1)
    rw [mixed_signs_code084]
    decide
  · exact Or.inr rfl

theorem mixed_row_code084_index009 :
    MixedNaturalRow directData (84 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 84 9 865 (12,61) (-1)
  · change directData.mixedMaps[84]!.pairNumbers[9]! = 865
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,61) 0 4 4 1 84
      masks012 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[9]! = (-1)
    rw [mixed_signs_code084]
    decide
  · exact Or.inr rfl

theorem mixed_row_code084_index010 :
    MixedNaturalRow directData (84 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 84 10 3827 (57,8) 1
  · change directData.mixedMaps[84]!.pairNumbers[10]! = 3827
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,8) 0 1 4 4 84
      masks057 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[10]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index011 :
    MixedNaturalRow directData (84 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 84 11 3895 (58,9) 1
  · change directData.mixedMaps[84]!.pairNumbers[11]! = 3895
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,9) 8 1 12 4 84
      masks058 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[11]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index012 :
    MixedNaturalRow directData (84 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 84 12 3963 (59,10) 1
  · change directData.mixedMaps[84]!.pairNumbers[12]! = 3963
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,10) 8 9 12 12 84
      masks059 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[12]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index013 :
    MixedNaturalRow directData (84 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 84 13 4031 (60,11) 1
  · change directData.mixedMaps[84]!.pairNumbers[13]! = 4031
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,11) 0 9 4 12 84
      masks060 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[13]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index014 :
    MixedNaturalRow directData (84 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 84 14 4309 (64,21) 1
  · change directData.mixedMaps[84]!.pairNumbers[14]! = 4309
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,21) 2 1 6 4 84
      masks064 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[14]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index015 :
    MixedNaturalRow directData (84 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 84 15 4383 (65,28) 1
  · change directData.mixedMaps[84]!.pairNumbers[15]! = 4383
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,28) 2 3 6 6 84
      masks065 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[15]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index016 :
    MixedNaturalRow directData (84 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 84 16 4457 (66,35) 1
  · change directData.mixedMaps[84]!.pairNumbers[16]! = 4457
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,35) 0 3 4 6 84
      masks066 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[16]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index017 :
    MixedNaturalRow directData (84 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 84 17 4154 (62,0) 1
  · change directData.mixedMaps[84]!.pairNumbers[17]! = 4154
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,0) 4 5 0 0 84
      masks062 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[17]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index018 :
    MixedNaturalRow directData (84 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 84 18 4099 (61,12) (-1)
  · change directData.mixedMaps[84]!.pairNumbers[18]! = 4099
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,12) 4 1 0 4 84
      masks061 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[18]! = (-1)
    rw [mixed_signs_code084]
    decide
  · exact Or.inr rfl

theorem mixed_row_code084_index019 :
    MixedNaturalRow directData (84 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 84 19 4225 (63,4) (-1)
  · change directData.mixedMaps[84]!.pairNumbers[19]! = 4225
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,4) 0 5 4 0 84
      masks063 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[19]! = (-1)
    rw [mixed_signs_code084]
    decide
  · exact Or.inr rfl

theorem mixed_row_code084_index020 :
    MixedNaturalRow directData (84 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 84 20 3191 (47,42) (-1)
  · change directData.mixedMaps[84]!.pairNumbers[20]! = 3191
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,42) 1 1 5 4 84
      masks047 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[20]! = (-1)
    rw [mixed_signs_code084]
    decide
  · exact Or.inr rfl

theorem mixed_row_code084_index021 :
    MixedNaturalRow directData (84 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 84 21 3521 (52,37) (-1)
  · change directData.mixedMaps[84]!.pairNumbers[21]! = 3521
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,37) 5 5 1 0 84
      masks052 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[21]! = (-1)
    rw [mixed_signs_code084]
    decide
  · exact Or.inr rfl

theorem mixed_row_code084_index022 :
    MixedNaturalRow directData (84 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 84 22 3460 (51,43) 1
  · change directData.mixedMaps[84]!.pairNumbers[22]! = 3460
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,43) 5 1 1 4 84
      masks051 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[22]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index023 :
    MixedNaturalRow directData (84 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 84 23 3592 (53,41) 1
  · change directData.mixedMaps[84]!.pairNumbers[23]! = 3592
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,41) 1 5 5 0 84
      masks053 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[23]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index024 :
    MixedNaturalRow directData (84 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 84 24 2531 (37,52) (-1)
  · change directData.mixedMaps[84]!.pairNumbers[24]! = 2531
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,52) 1 0 5 5 84
      masks037 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[24]! = (-1)
    rw [mixed_signs_code084]
    decide
  · exact Or.inr rfl

theorem mixed_row_code084_index025 :
    MixedNaturalRow directData (84 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 84 25 2861 (42,47) (-1)
  · change directData.mixedMaps[84]!.pairNumbers[25]! = 2861
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,47) 5 4 1 1 84
      masks042 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[25]! = (-1)
    rw [mixed_signs_code084]
    decide
  · exact Or.inr rfl

theorem mixed_row_code084_index026 :
    MixedNaturalRow directData (84 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 84 26 2800 (41,53) 1
  · change directData.mixedMaps[84]!.pairNumbers[26]! = 2800
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,53) 5 0 1 5 84
      masks041 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[26]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_row_code084_index027 :
    MixedNaturalRow directData (84 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 84 27 2932 (43,51) 1
  · change directData.mixedMaps[84]!.pairNumbers[27]! = 2932
    rw [mixed_numbers_code084]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,51) 1 4 5 1 84
      masks043 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[84]!.signs[27]! = 1
    rw [mixed_signs_code084]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code084 :
    ∀ i : Fin ((mixedCoordinates directData).gram 84).dimension,
      MixedRowSound directData (84 : Fin 256) i := by
  apply mixed_rows_of_natural directData 84 28 mixed_dimension_code084
  intro j
  fin_cases j
  · exact mixed_row_code084_index000
  · exact mixed_row_code084_index001
  · exact mixed_row_code084_index002
  · exact mixed_row_code084_index003
  · exact mixed_row_code084_index004
  · exact mixed_row_code084_index005
  · exact mixed_row_code084_index006
  · exact mixed_row_code084_index007
  · exact mixed_row_code084_index008
  · exact mixed_row_code084_index009
  · exact mixed_row_code084_index010
  · exact mixed_row_code084_index011
  · exact mixed_row_code084_index012
  · exact mixed_row_code084_index013
  · exact mixed_row_code084_index014
  · exact mixed_row_code084_index015
  · exact mixed_row_code084_index016
  · exact mixed_row_code084_index017
  · exact mixed_row_code084_index018
  · exact mixed_row_code084_index019
  · exact mixed_row_code084_index020
  · exact mixed_row_code084_index021
  · exact mixed_row_code084_index022
  · exact mixed_row_code084_index023
  · exact mixed_row_code084_index024
  · exact mixed_row_code084_index025
  · exact mixed_row_code084_index026
  · exact mixed_row_code084_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
