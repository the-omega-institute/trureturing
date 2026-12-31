/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode049/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code049 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode049/Rows000To013.holo_rows_code049
   digest: Exact holo_rows_code049 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code049Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code049_index000 :
    HoloNaturalRow directData (49 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 49 0 56 (sortPair 0 56) 1
  · change directData.holoMaps[49]!.pairNumbers[0]! = 56
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 56 (sortPair 0 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 56) 0 0 1 3 49
      masks000 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[0]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index001 :
    HoloNaturalRow directData (49 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 49 1 1592 (sortPair 30 47) 1
  · change directData.holoMaps[49]!.pairNumbers[1]! = 1592
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1592 (sortPair 30 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 47) 0 2 1 1 49
      masks030 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[1]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index002 :
    HoloNaturalRow directData (49 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 49 2 1629 (sortPair 31 48) 1
  · change directData.holoMaps[49]!.pairNumbers[2]! = 1629
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1629 (sortPair 31 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 48) 8 2 9 1 49
      masks031 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[2]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index003 :
    HoloNaturalRow directData (49 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 49 3 1665 (sortPair 32 49) 1
  · change directData.holoMaps[49]!.pairNumbers[3]! = 1665
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1665 (sortPair 32 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 49) 8 10 9 9 49
      masks032 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[3]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index004 :
    HoloNaturalRow directData (49 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 49 4 1700 (sortPair 33 50) 1
  · change directData.holoMaps[49]!.pairNumbers[4]! = 1700
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1700 (sortPair 33 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 50) 0 10 1 9 49
      masks033 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[4]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index005 :
    HoloNaturalRow directData (49 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 49 5 1734 (sortPair 34 51) 1
  · change directData.holoMaps[49]!.pairNumbers[5]! = 1734
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1734 (sortPair 34 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 51) 4 2 5 1 49
      masks034 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[5]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index006 :
    HoloNaturalRow directData (49 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 49 6 1767 (sortPair 35 52) 1
  · change directData.holoMaps[49]!.pairNumbers[6]! = 1767
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1767 (sortPair 35 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 52) 4 6 5 5 49
      masks035 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[6]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index007 :
    HoloNaturalRow directData (49 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 49 7 1799 (sortPair 36 53) 1
  · change directData.holoMaps[49]!.pairNumbers[7]! = 1799
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1799 (sortPair 36 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 53) 0 6 1 5 49
      masks036 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[7]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index008 :
    HoloNaturalRow directData (49 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 49 8 1319 (sortPair 23 54) (-1)
  · change directData.holoMaps[49]!.pairNumbers[8]! = 1319
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1319 (sortPair 23 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 54) 2 2 3 1 49
      masks023 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[8]! = (-1)
    rw [holo_signs_code049]
    decide
  · exact Or.inr rfl

theorem holo_row_code049_index009 :
    HoloNaturalRow directData (49 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 49 9 991 (sortPair 16 55) (-1)
  · change directData.holoMaps[49]!.pairNumbers[9]! = 991
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 991 (sortPair 16 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 55) 2 0 3 3 49
      masks016 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[9]! = (-1)
    rw [holo_signs_code049]
    decide
  · exact Or.inr rfl

theorem holo_row_code049_index010 :
    HoloNaturalRow directData (49 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 49 10 1842 (sortPair 37 66) (-1)
  · change directData.holoMaps[49]!.pairNumbers[10]! = 1842
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 1842 (sortPair 37 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 66) 1 0 0 3 49
      masks037 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[10]! = (-1)
    rw [holo_signs_code049]
    decide
  · exact Or.inr rfl

theorem holo_row_code049_index011 :
    HoloNaturalRow directData (49 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 49 11 2058 (sortPair 46 57) (-1)
  · change directData.holoMaps[49]!.pairNumbers[11]! = 2058
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 2058 (sortPair 46 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 57) 1 2 0 1 49
      masks046 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[11]! = (-1)
    rw [holo_signs_code049]
    decide
  · exact Or.inr rfl

theorem holo_row_code049_index012 :
    HoloNaturalRow directData (49 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 49 12 2044 (sortPair 45 64) 1
  · change directData.holoMaps[49]!.pairNumbers[12]! = 2044
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 2044 (sortPair 45 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 64) 3 2 2 1 49
      masks045 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[12]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_row_code049_index013 :
    HoloNaturalRow directData (49 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 49 13 2023 (sortPair 44 65) 1
  · change directData.holoMaps[49]!.pairNumbers[13]! = 2023
    rw [holo_numbers_code049]
    decide
  · exact row_decode_of_list_query directData 2023 (sortPair 44 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 65) 3 0 2 3 49
      masks044 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[49]!.signs[13]! = 1
    rw [holo_signs_code049]
    decide
  · exact Or.inl rfl

theorem holo_rows_code049 :
    ∀ i : Fin ((holoCoordinates directData).gram 49).dimension,
      HoloRowSound directData (49 : Fin 256) i := by
  apply holo_rows_of_natural directData 49 14 holo_dimension_code049
  intro j
  fin_cases j
  · exact holo_row_code049_index000
  · exact holo_row_code049_index001
  · exact holo_row_code049_index002
  · exact holo_row_code049_index003
  · exact holo_row_code049_index004
  · exact holo_row_code049_index005
  · exact holo_row_code049_index006
  · exact holo_row_code049_index007
  · exact holo_row_code049_index008
  · exact holo_row_code049_index009
  · exact holo_row_code049_index010
  · exact holo_row_code049_index011
  · exact holo_row_code049_index012
  · exact holo_row_code049_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
