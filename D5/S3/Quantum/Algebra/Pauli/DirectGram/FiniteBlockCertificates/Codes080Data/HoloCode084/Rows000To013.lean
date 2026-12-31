/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode084/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code084 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode084/Rows000To013.holo_rows_code084
   digest: Exact holo_rows_code084 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code084Facts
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
