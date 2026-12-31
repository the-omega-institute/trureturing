/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode093/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code093 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode093/Rows000To008.holo_rows_code093
   digest: Exact holo_rows_code093 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code093Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code093_index000 :
    HoloNaturalRow directData (93 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 93 0 118 (sortPair 1 52) 1
  · change directData.holoMaps[93]!.pairNumbers[0]! = 118
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 118 (sortPair 1 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 52) 8 0 5 5 93
      masks001 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[0]! = 1
    rw [holo_signs_code093]
    decide
  · exact Or.inl rfl

theorem holo_row_code093_index001 :
    HoloNaturalRow directData (93 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 93 1 548 (sortPair 8 48) 1
  · change directData.holoMaps[93]!.pairNumbers[1]! = 548
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 548 (sortPair 8 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 48) 4 4 9 1 93
      masks008 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[1]! = 1
    rw [holo_signs_code093]
    decide
  · exact Or.inl rfl

theorem holo_row_code093_index002 :
    HoloNaturalRow directData (93 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 93 2 605 (sortPair 9 47) 1
  · change directData.holoMaps[93]!.pairNumbers[2]! = 605
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 605 (sortPair 9 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 47) 12 4 1 1 93
      masks009 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[2]! = 1
    rw [holo_signs_code093]
    decide
  · exact Or.inl rfl

theorem holo_row_code093_index003 :
    HoloNaturalRow directData (93 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 93 3 665 (sortPair 10 50) 1
  · change directData.holoMaps[93]!.pairNumbers[3]! = 665
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 665 (sortPair 10 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 50) 12 12 1 9 93
      masks010 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[3]! = 1
    rw [holo_signs_code093]
    decide
  · exact Or.inl rfl

theorem holo_row_code093_index004 :
    HoloNaturalRow directData (93 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 93 4 720 (sortPair 11 49) 1
  · change directData.holoMaps[93]!.pairNumbers[4]! = 720
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 720 (sortPair 11 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 49) 4 12 9 9 93
      masks011 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[4]! = 1
    rw [holo_signs_code093]
    decide
  · exact Or.inl rfl

theorem holo_row_code093_index005 :
    HoloNaturalRow directData (93 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 93 5 373 (sortPair 5 53) (-1)
  · change directData.holoMaps[93]!.pairNumbers[5]! = 373
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 373 (sortPair 5 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 53) 12 0 1 5 93
      masks005 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[5]! = (-1)
    rw [holo_signs_code093]
    decide
  · exact Or.inr rfl

theorem holo_row_code093_index006 :
    HoloNaturalRow directData (93 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 93 6 831 (sortPair 13 51) (-1)
  · change directData.holoMaps[93]!.pairNumbers[6]! = 831
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 831 (sortPair 13 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 51) 8 4 5 1 93
      masks013 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[6]! = (-1)
    rw [holo_signs_code093]
    decide
  · exact Or.inr rfl

theorem holo_row_code093_index007 :
    HoloNaturalRow directData (93 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 93 7 1867 (sortPair 38 62) (-1)
  · change directData.holoMaps[93]!.pairNumbers[7]! = 1867
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 1867 (sortPair 38 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 62) 9 0 4 5 93
      masks038 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[7]! = (-1)
    rw [holo_signs_code093]
    decide
  · exact Or.inr rfl

theorem holo_row_code093_index008 :
    HoloNaturalRow directData (93 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 93 8 1969 (sortPair 42 58) (-1)
  · change directData.holoMaps[93]!.pairNumbers[8]! = 1969
    rw [holo_numbers_code093]
    decide
  · exact row_decode_of_list_query directData 1969 (sortPair 42 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 58) 5 4 8 1 93
      masks042 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[93]!.signs[8]! = (-1)
    rw [holo_signs_code093]
    decide
  · exact Or.inr rfl

theorem holo_rows_code093 :
    ∀ i : Fin ((holoCoordinates directData).gram 93).dimension,
      HoloRowSound directData (93 : Fin 256) i := by
  apply holo_rows_of_natural directData 93 9 holo_dimension_code093
  intro j
  fin_cases j
  · exact holo_row_code093_index000
  · exact holo_row_code093_index001
  · exact holo_row_code093_index002
  · exact holo_row_code093_index003
  · exact holo_row_code093_index004
  · exact holo_row_code093_index005
  · exact holo_row_code093_index006
  · exact holo_row_code093_index007
  · exact holo_row_code093_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
