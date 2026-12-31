/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode149/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code149 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode149/Rows000To008.holo_rows_code149
   digest: Exact holo_rows_code149 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code149Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code149_index000 :
    HoloNaturalRow directData (149 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 149 0 246 (sortPair 3 51) 1
  · change directData.holoMaps[149]!.pairNumbers[0]! = 246
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 246 (sortPair 3 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 51) 0 8 5 1 149
      masks003 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[0]! = 1
    rw [holo_signs_code149]
    decide
  · exact Or.inl rfl

theorem holo_row_code149_index001 :
    HoloNaturalRow directData (149 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 149 1 308 (sortPair 4 50) 1
  · change directData.holoMaps[149]!.pairNumbers[1]! = 308
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 308 (sortPair 4 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 50) 4 0 1 9 149
      masks004 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[1]! = 1
    rw [holo_signs_code149]
    decide
  · exact Or.inl rfl

theorem holo_row_code149_index002 :
    HoloNaturalRow directData (149 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 149 2 488 (sortPair 7 47) 1
  · change directData.holoMaps[149]!.pairNumbers[2]! = 488
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 488 (sortPair 7 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 47) 4 8 1 1 149
      masks007 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[2]! = 1
    rw [holo_signs_code149]
    decide
  · exact Or.inl rfl

theorem holo_row_code149_index003 :
    HoloNaturalRow directData (149 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 149 3 429 (sortPair 6 48) (-1)
  · change directData.holoMaps[149]!.pairNumbers[3]! = 429
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 429 (sortPair 6 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 48) 12 8 9 1 149
      masks006 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[3]! = (-1)
    rw [holo_signs_code149]
    decide
  · exact Or.inr rfl

theorem holo_row_code149_index004 :
    HoloNaturalRow directData (149 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 149 4 369 (sortPair 5 49) (-1)
  · change directData.holoMaps[149]!.pairNumbers[4]! = 369
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 369 (sortPair 5 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 49) 12 0 9 9 149
      masks005 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[4]! = (-1)
    rw [holo_signs_code149]
    decide
  · exact Or.inr rfl

theorem holo_row_code149_index005 :
    HoloNaturalRow directData (149 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 149 5 724 (sortPair 11 53) 1
  · change directData.holoMaps[149]!.pairNumbers[5]! = 724
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 724 (sortPair 11 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 53) 4 12 1 5 149
      masks011 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[5]! = 1
    rw [holo_signs_code149]
    decide
  · exact Or.inl rfl

theorem holo_row_code149_index006 :
    HoloNaturalRow directData (149 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 149 6 937 (sortPair 15 52) 1
  · change directData.holoMaps[149]!.pairNumbers[6]! = 937
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 937 (sortPair 15 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 52) 0 12 5 5 149
      masks015 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[6]! = 1
    rw [holo_signs_code149]
    decide
  · exact Or.inl rfl

theorem holo_row_code149_index007 :
    HoloNaturalRow directData (149 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 149 7 1921 (sortPair 40 61) (-1)
  · change directData.holoMaps[149]!.pairNumbers[7]! = 1921
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 1921 (sortPair 40 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 61) 1 8 4 1 149
      masks040 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[7]! = (-1)
    rw [holo_signs_code149]
    decide
  · exact Or.inr rfl

theorem holo_row_code149_index008 :
    HoloNaturalRow directData (149 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 149 8 1946 (sortPair 41 60) (-1)
  · change directData.holoMaps[149]!.pairNumbers[8]! = 1946
    rw [holo_numbers_code149]
    decide
  · exact row_decode_of_list_query directData 1946 (sortPair 41 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 60) 5 0 0 9 149
      masks041 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[149]!.signs[8]! = (-1)
    rw [holo_signs_code149]
    decide
  · exact Or.inr rfl

theorem holo_rows_code149 :
    ∀ i : Fin ((holoCoordinates directData).gram 149).dimension,
      HoloRowSound directData (149 : Fin 256) i := by
  apply holo_rows_of_natural directData 149 9 holo_dimension_code149
  intro j
  fin_cases j
  · exact holo_row_code149_index000
  · exact holo_row_code149_index001
  · exact holo_row_code149_index002
  · exact holo_row_code149_index003
  · exact holo_row_code149_index004
  · exact holo_row_code149_index005
  · exact holo_row_code149_index006
  · exact holo_row_code149_index007
  · exact holo_row_code149_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
