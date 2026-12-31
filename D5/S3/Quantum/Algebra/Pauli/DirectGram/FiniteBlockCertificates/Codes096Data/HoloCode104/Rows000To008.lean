/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode104/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code104 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode104/Rows000To008.holo_rows_code104
   digest: Exact holo_rows_code104 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code104Facts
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
