/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode088/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code088 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode088/Rows000To008.holo_rows_code088
   digest: Exact holo_rows_code088 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code088Facts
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
