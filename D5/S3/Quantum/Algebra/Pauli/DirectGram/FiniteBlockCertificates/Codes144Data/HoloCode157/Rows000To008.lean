/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode157/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code157 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode157/Rows000To008.holo_rows_code157
   digest: Exact holo_rows_code157 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code157Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code157_index000 :
    HoloNaturalRow directData (157 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 157 0 182 (sortPair 2 51) 1
  · change directData.holoMaps[157]!.pairNumbers[0]! = 182
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 182 (sortPair 2 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 51) 8 8 5 1 157
      masks002 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[0]! = 1
    rw [holo_signs_code157]
    decide
  · exact Or.inl rfl

theorem holo_row_code157_index001 :
    HoloNaturalRow directData (157 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 157 1 307 (sortPair 4 49) 1
  · change directData.holoMaps[157]!.pairNumbers[1]! = 307
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 307 (sortPair 4 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 49) 4 0 9 9 157
      masks004 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[1]! = 1
    rw [holo_signs_code157]
    decide
  · exact Or.inl rfl

theorem holo_row_code157_index002 :
    HoloNaturalRow directData (157 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 157 2 428 (sortPair 6 47) 1
  · change directData.holoMaps[157]!.pairNumbers[2]! = 428
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 428 (sortPair 6 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 47) 12 8 1 1 157
      masks006 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[2]! = 1
    rw [holo_signs_code157]
    decide
  · exact Or.inl rfl

theorem holo_row_code157_index003 :
    HoloNaturalRow directData (157 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 157 3 370 (sortPair 5 50) (-1)
  · change directData.holoMaps[157]!.pairNumbers[3]! = 370
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 370 (sortPair 5 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 50) 12 0 1 9 157
      masks005 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[3]! = (-1)
    rw [holo_signs_code157]
    decide
  · exact Or.inr rfl

theorem holo_row_code157_index004 :
    HoloNaturalRow directData (157 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 157 4 489 (sortPair 7 48) (-1)
  · change directData.holoMaps[157]!.pairNumbers[4]! = 489
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 489 (sortPair 7 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 48) 4 8 9 1 157
      masks007 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[4]! = (-1)
    rw [holo_signs_code157]
    decide
  · exact Or.inr rfl

theorem holo_row_code157_index005 :
    HoloNaturalRow directData (157 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 157 5 668 (sortPair 10 53) 1
  · change directData.holoMaps[157]!.pairNumbers[5]! = 668
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 668 (sortPair 10 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 53) 12 12 1 5 157
      masks010 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[5]! = 1
    rw [holo_signs_code157]
    decide
  · exact Or.inl rfl

theorem holo_row_code157_index006 :
    HoloNaturalRow directData (157 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 157 6 885 (sortPair 14 52) 1
  · change directData.holoMaps[157]!.pairNumbers[6]! = 885
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 885 (sortPair 14 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 52) 8 12 5 5 157
      masks014 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[6]! = 1
    rw [holo_signs_code157]
    decide
  · exact Or.inl rfl

theorem holo_row_code157_index007 :
    HoloNaturalRow directData (157 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 157 7 1894 (sortPair 39 61) (-1)
  · change directData.holoMaps[157]!.pairNumbers[7]! = 1894
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 1894 (sortPair 39 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 61) 9 8 4 1 157
      masks039 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[7]! = (-1)
    rw [holo_signs_code157]
    decide
  · exact Or.inr rfl

theorem holo_row_code157_index008 :
    HoloNaturalRow directData (157 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 157 8 1945 (sortPair 41 59) (-1)
  · change directData.holoMaps[157]!.pairNumbers[8]! = 1945
    rw [holo_numbers_code157]
    decide
  · exact row_decode_of_list_query directData 1945 (sortPair 41 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 59) 5 0 8 9 157
      masks041 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[157]!.signs[8]! = (-1)
    rw [holo_signs_code157]
    decide
  · exact Or.inr rfl

theorem holo_rows_code157 :
    ∀ i : Fin ((holoCoordinates directData).gram 157).dimension,
      HoloRowSound directData (157 : Fin 256) i := by
  apply holo_rows_of_natural directData 157 9 holo_dimension_code157
  intro j
  fin_cases j
  · exact holo_row_code157_index000
  · exact holo_row_code157_index001
  · exact holo_row_code157_index002
  · exact holo_row_code157_index003
  · exact holo_row_code157_index004
  · exact holo_row_code157_index005
  · exact holo_row_code157_index006
  · exact holo_row_code157_index007
  · exact holo_row_code157_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
