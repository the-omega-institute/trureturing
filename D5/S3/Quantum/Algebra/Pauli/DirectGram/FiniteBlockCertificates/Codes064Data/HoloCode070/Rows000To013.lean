/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode070/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code070 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode070/Rows000To013.holo_rows_code070
   digest: Exact holo_rows_code070 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code070Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code070_index000 :
    HoloNaturalRow directData (70 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 70 0 21 (sortPair 0 21) 1
  · change directData.holoMaps[70]!.pairNumbers[0]! = 21
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 21 (sortPair 0 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 21) 0 0 6 4 70
      masks000 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[0]! = 1
    rw [holo_signs_code070]
    decide
  · exact Or.inl rfl

theorem holo_row_code070_index001 :
    HoloNaturalRow directData (70 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 70 1 516 (sortPair 8 16) 1
  · change directData.holoMaps[70]!.pairNumbers[1]! = 516
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 516 (sortPair 8 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 16) 4 4 2 0 70
      masks008 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[1]! = 1
    rw [holo_signs_code070]
    decide
  · exact Or.inl rfl

theorem holo_row_code070_index002 :
    HoloNaturalRow directData (70 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 70 2 575 (sortPair 9 17) 1
  · change directData.holoMaps[70]!.pairNumbers[2]! = 575
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 575 (sortPair 9 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 17) 12 4 10 0 70
      masks009 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[2]! = 1
    rw [holo_signs_code070]
    decide
  · exact Or.inl rfl

theorem holo_row_code070_index003 :
    HoloNaturalRow directData (70 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 70 3 633 (sortPair 10 18) 1
  · change directData.holoMaps[70]!.pairNumbers[3]! = 633
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 633 (sortPair 10 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 18) 12 12 10 8 70
      masks010 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[3]! = 1
    rw [holo_signs_code070]
    decide
  · exact Or.inl rfl

theorem holo_row_code070_index004 :
    HoloNaturalRow directData (70 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 70 4 690 (sortPair 11 19) 1
  · change directData.holoMaps[70]!.pairNumbers[4]! = 690
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 690 (sortPair 11 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 19) 4 12 2 8 70
      masks011 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[4]! = 1
    rw [holo_signs_code070]
    decide
  · exact Or.inl rfl

theorem holo_row_code070_index005 :
    HoloNaturalRow directData (70 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 70 5 1955 (sortPair 42 44) 1
  · change directData.holoMaps[70]!.pairNumbers[5]! = 1955
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 1955 (sortPair 42 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 44) 5 4 3 0 70
      masks042 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[5]! = 1
    rw [holo_signs_code070]
    decide
  · exact Or.inl rfl

theorem holo_row_code070_index006 :
    HoloNaturalRow directData (70 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 70 6 2160 (sortPair 52 54) 1
  · change directData.holoMaps[70]!.pairNumbers[6]! = 2160
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 2160 (sortPair 52 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 54) 5 5 3 1 70
      masks052 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[6]! = 1
    rw [holo_signs_code070]
    decide
  · exact Or.inl rfl

theorem holo_row_code070_index007 :
    HoloNaturalRow directData (70 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 70 7 2265 (sortPair 62 64) 1
  · change directData.holoMaps[70]!.pairNumbers[7]! = 2265
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 2265 (sortPair 62 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 62 64) 4 5 2 1 70
      masks062 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[7]! = 1
    rw [holo_signs_code070]
    decide
  · exact Or.inl rfl

theorem holo_row_code070_index008 :
    HoloNaturalRow directData (70 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 70 8 280 (sortPair 4 22) (-1)
  · change directData.holoMaps[70]!.pairNumbers[8]! = 280
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 280 (sortPair 4 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 22) 4 0 2 4 70
      masks004 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[8]! = (-1)
    rw [holo_signs_code070]
    decide
  · exact Or.inr rfl

theorem holo_row_code070_index009 :
    HoloNaturalRow directData (70 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 70 9 746 (sortPair 12 20) (-1)
  · change directData.holoMaps[70]!.pairNumbers[9]! = 746
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 746 (sortPair 12 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 20) 0 4 6 0 70
      masks012 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[9]! = (-1)
    rw [holo_signs_code070]
    decide
  · exact Or.inr rfl

theorem holo_row_code070_index010 :
    HoloNaturalRow directData (70 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 70 10 1300 (sortPair 23 35) 1
  · change directData.holoMaps[70]!.pairNumbers[10]! = 1300
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 1300 (sortPair 23 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 35) 2 2 4 6 70
      masks023 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[10]! = 1
    rw [holo_signs_code070]
    decide
  · exact Or.inl rfl

theorem holo_row_code070_index011 :
    HoloNaturalRow directData (70 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 70 11 1500 (sortPair 28 30) 1
  · change directData.holoMaps[70]!.pairNumbers[11]! = 1500
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 1500 (sortPair 28 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 30) 6 6 0 2 70
      masks028 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[11]! = 1
    rw [holo_signs_code070]
    decide
  · exact Or.inl rfl

theorem holo_row_code070_index012 :
    HoloNaturalRow directData (70 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 70 12 1467 (sortPair 27 36) (-1)
  · change directData.holoMaps[70]!.pairNumbers[12]! = 1467
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 1467 (sortPair 27 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 36) 6 2 0 6 70
      masks027 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[12]! = (-1)
    rw [holo_signs_code070]
    decide
  · exact Or.inr rfl

theorem holo_row_code070_index013 :
    HoloNaturalRow directData (70 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 70 13 1542 (sortPair 29 34) (-1)
  · change directData.holoMaps[70]!.pairNumbers[13]! = 1542
    rw [holo_numbers_code070]
    decide
  · exact row_decode_of_list_query directData 1542 (sortPair 29 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 34) 2 6 4 2 70
      masks029 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[70]!.signs[13]! = (-1)
    rw [holo_signs_code070]
    decide
  · exact Or.inr rfl

theorem holo_rows_code070 :
    ∀ i : Fin ((holoCoordinates directData).gram 70).dimension,
      HoloRowSound directData (70 : Fin 256) i := by
  apply holo_rows_of_natural directData 70 14 holo_dimension_code070
  intro j
  fin_cases j
  · exact holo_row_code070_index000
  · exact holo_row_code070_index001
  · exact holo_row_code070_index002
  · exact holo_row_code070_index003
  · exact holo_row_code070_index004
  · exact holo_row_code070_index005
  · exact holo_row_code070_index006
  · exact holo_row_code070_index007
  · exact holo_row_code070_index008
  · exact holo_row_code070_index009
  · exact holo_row_code070_index010
  · exact holo_row_code070_index011
  · exact holo_row_code070_index012
  · exact holo_row_code070_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
