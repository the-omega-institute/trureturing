/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode217/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code217 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode217/Rows000To008.holo_rows_code217
   digest: Exact holo_rows_code217 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code217Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code217_index000 :
    HoloNaturalRow directData (217 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 217 0 184 (sortPair 2 53) 1
  · change directData.holoMaps[217]!.pairNumbers[0]! = 184
    rw [holo_numbers_code217]
    decide
  · exact row_decode_of_list_query directData 184 (sortPair 2 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 53) 8 8 1 5 217
      masks002 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[217]!.signs[0]! = 1
    rw [holo_signs_code217]
    decide
  · exact Or.inl rfl

theorem holo_row_code217_index001 :
    HoloNaturalRow directData (217 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 217 1 775 (sortPair 12 49) 1
  · change directData.holoMaps[217]!.pairNumbers[1]! = 775
    rw [holo_numbers_code217]
    decide
  · exact row_decode_of_list_query directData 775 (sortPair 12 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 49) 0 4 9 9 217
      masks012 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[217]!.signs[1]! = 1
    rw [holo_signs_code217]
    decide
  · exact Or.inl rfl

theorem holo_row_code217_index002 :
    HoloNaturalRow directData (217 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 217 2 880 (sortPair 14 47) 1
  · change directData.holoMaps[217]!.pairNumbers[2]! = 880
    rw [holo_numbers_code217]
    decide
  · exact row_decode_of_list_query directData 880 (sortPair 14 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 47) 8 12 1 1 217
      masks014 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[217]!.signs[2]! = 1
    rw [holo_signs_code217]
    decide
  · exact Or.inl rfl

theorem holo_row_code217_index003 :
    HoloNaturalRow directData (217 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 217 3 830 (sortPair 13 50) (-1)
  · change directData.holoMaps[217]!.pairNumbers[3]! = 830
    rw [holo_numbers_code217]
    decide
  · exact row_decode_of_list_query directData 830 (sortPair 13 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 50) 8 4 1 9 217
      masks013 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[217]!.signs[3]! = (-1)
    rw [holo_signs_code217]
    decide
  · exact Or.inr rfl

theorem holo_row_code217_index004 :
    HoloNaturalRow directData (217 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 217 4 933 (sortPair 15 48) (-1)
  · change directData.holoMaps[217]!.pairNumbers[4]! = 933
    rw [holo_numbers_code217]
    decide
  · exact row_decode_of_list_query directData 933 (sortPair 15 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 48) 0 12 9 1 217
      masks015 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[217]!.signs[4]! = (-1)
    rw [holo_signs_code217]
    decide
  · exact Or.inr rfl

theorem holo_row_code217_index005 :
    HoloNaturalRow directData (217 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 217 5 666 (sortPair 10 51) (-1)
  · change directData.holoMaps[217]!.pairNumbers[5]! = 666
    rw [holo_numbers_code217]
    decide
  · exact row_decode_of_list_query directData 666 (sortPair 10 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 51) 12 12 5 1 217
      masks010 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[217]!.signs[5]! = (-1)
    rw [holo_signs_code217]
    decide
  · exact Or.inr rfl

theorem holo_row_code217_index006 :
    HoloNaturalRow directData (217 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 217 6 433 (sortPair 6 52) (-1)
  · change directData.holoMaps[217]!.pairNumbers[6]! = 433
    rw [holo_numbers_code217]
    decide
  · exact row_decode_of_list_query directData 433 (sortPair 6 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 52) 12 8 5 5 217
      masks006 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[217]!.signs[6]! = (-1)
    rw [holo_signs_code217]
    decide
  · exact Or.inr rfl

theorem holo_row_code217_index007 :
    HoloNaturalRow directData (217 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 217 7 1896 (sortPair 39 63) (-1)
  · change directData.holoMaps[217]!.pairNumbers[7]! = 1896
    rw [holo_numbers_code217]
    decide
  · exact row_decode_of_list_query directData 1896 (sortPair 39 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 63) 9 8 0 5 217
      masks039 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[217]!.signs[7]! = (-1)
    rw [holo_signs_code217]
    decide
  · exact Or.inr rfl

theorem holo_row_code217_index008 :
    HoloNaturalRow directData (217 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 217 8 1994 (sortPair 43 59) (-1)
  · change directData.holoMaps[217]!.pairNumbers[8]! = 1994
    rw [holo_numbers_code217]
    decide
  · exact row_decode_of_list_query directData 1994 (sortPair 43 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 59) 1 4 8 9 217
      masks043 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[217]!.signs[8]! = (-1)
    rw [holo_signs_code217]
    decide
  · exact Or.inr rfl

theorem holo_rows_code217 :
    ∀ i : Fin ((holoCoordinates directData).gram 217).dimension,
      HoloRowSound directData (217 : Fin 256) i := by
  apply holo_rows_of_natural directData 217 9 holo_dimension_code217
  intro j
  fin_cases j
  · exact holo_row_code217_index000
  · exact holo_row_code217_index001
  · exact holo_row_code217_index002
  · exact holo_row_code217_index003
  · exact holo_row_code217_index004
  · exact holo_row_code217_index005
  · exact holo_row_code217_index006
  · exact holo_row_code217_index007
  · exact holo_row_code217_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
