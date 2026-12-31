/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode209/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code209 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode209/Rows000To008.holo_rows_code209
   digest: Exact holo_rows_code209 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code209Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code209_index000 :
    HoloNaturalRow directData (209 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 209 0 248 (sortPair 3 53) 1
  · change directData.holoMaps[209]!.pairNumbers[0]! = 248
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 248 (sortPair 3 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 53) 0 8 1 5 209
      masks003 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[0]! = 1
    rw [holo_signs_code209]
    decide
  · exact Or.inl rfl

theorem holo_row_code209_index001 :
    HoloNaturalRow directData (209 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 209 1 776 (sortPair 12 50) 1
  · change directData.holoMaps[209]!.pairNumbers[1]! = 776
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 776 (sortPair 12 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 50) 0 4 1 9 209
      masks012 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[1]! = 1
    rw [holo_signs_code209]
    decide
  · exact Or.inl rfl

theorem holo_row_code209_index002 :
    HoloNaturalRow directData (209 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 209 2 932 (sortPair 15 47) 1
  · change directData.holoMaps[209]!.pairNumbers[2]! = 932
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 932 (sortPair 15 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 47) 0 12 1 1 209
      masks015 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[2]! = 1
    rw [holo_signs_code209]
    decide
  · exact Or.inl rfl

theorem holo_row_code209_index003 :
    HoloNaturalRow directData (209 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 209 3 881 (sortPair 14 48) (-1)
  · change directData.holoMaps[209]!.pairNumbers[3]! = 881
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 881 (sortPair 14 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 48) 8 12 9 1 209
      masks014 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[3]! = (-1)
    rw [holo_signs_code209]
    decide
  · exact Or.inr rfl

theorem holo_row_code209_index004 :
    HoloNaturalRow directData (209 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 209 4 829 (sortPair 13 49) (-1)
  · change directData.holoMaps[209]!.pairNumbers[4]! = 829
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 829 (sortPair 13 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 49) 8 4 9 9 209
      masks013 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[4]! = (-1)
    rw [holo_signs_code209]
    decide
  · exact Or.inr rfl

theorem holo_row_code209_index005 :
    HoloNaturalRow directData (209 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 209 5 722 (sortPair 11 51) (-1)
  · change directData.holoMaps[209]!.pairNumbers[5]! = 722
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 722 (sortPair 11 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 51) 4 12 5 1 209
      masks011 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[5]! = (-1)
    rw [holo_signs_code209]
    decide
  · exact Or.inr rfl

theorem holo_row_code209_index006 :
    HoloNaturalRow directData (209 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 209 6 493 (sortPair 7 52) (-1)
  · change directData.holoMaps[209]!.pairNumbers[6]! = 493
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 493 (sortPair 7 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 52) 4 8 5 5 209
      masks007 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[6]! = (-1)
    rw [holo_signs_code209]
    decide
  · exact Or.inr rfl

theorem holo_row_code209_index007 :
    HoloNaturalRow directData (209 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 209 7 1923 (sortPair 40 63) (-1)
  · change directData.holoMaps[209]!.pairNumbers[7]! = 1923
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 1923 (sortPair 40 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 63) 1 8 0 5 209
      masks040 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[7]! = (-1)
    rw [holo_signs_code209]
    decide
  · exact Or.inr rfl

theorem holo_row_code209_index008 :
    HoloNaturalRow directData (209 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 209 8 1995 (sortPair 43 60) (-1)
  · change directData.holoMaps[209]!.pairNumbers[8]! = 1995
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 1995 (sortPair 43 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 60) 1 4 0 9 209
      masks043 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[8]! = (-1)
    rw [holo_signs_code209]
    decide
  · exact Or.inr rfl

theorem holo_rows_code209 :
    ∀ i : Fin ((holoCoordinates directData).gram 209).dimension,
      HoloRowSound directData (209 : Fin 256) i := by
  apply holo_rows_of_natural directData 209 9 holo_dimension_code209
  intro j
  fin_cases j
  · exact holo_row_code209_index000
  · exact holo_row_code209_index001
  · exact holo_row_code209_index002
  · exact holo_row_code209_index003
  · exact holo_row_code209_index004
  · exact holo_row_code209_index005
  · exact holo_row_code209_index006
  · exact holo_row_code209_index007
  · exact holo_row_code209_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
