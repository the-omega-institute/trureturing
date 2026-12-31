/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode208/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code208 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode208/Rows000To008.holo_rows_code208
   digest: Exact holo_rows_code208 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code208Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code208_index000 :
    HoloNaturalRow directData (208 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 208 0 258 (sortPair 3 63) 1
  · change directData.holoMaps[208]!.pairNumbers[0]! = 258
    rw [holo_numbers_code208]
    decide
  · exact row_decode_of_list_query directData 258 (sortPair 3 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 63) 0 8 0 5 208
      masks003 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[208]!.signs[0]! = 1
    rw [holo_signs_code208]
    decide
  · exact Or.inl rfl

theorem holo_row_code208_index001 :
    HoloNaturalRow directData (208 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 208 1 786 (sortPair 12 60) 1
  · change directData.holoMaps[208]!.pairNumbers[1]! = 786
    rw [holo_numbers_code208]
    decide
  · exact row_decode_of_list_query directData 786 (sortPair 12 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 60) 0 4 0 9 208
      masks012 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[208]!.signs[1]! = 1
    rw [holo_signs_code208]
    decide
  · exact Or.inl rfl

theorem holo_row_code208_index002 :
    HoloNaturalRow directData (208 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 208 2 942 (sortPair 15 57) 1
  · change directData.holoMaps[208]!.pairNumbers[2]! = 942
    rw [holo_numbers_code208]
    decide
  · exact row_decode_of_list_query directData 942 (sortPair 15 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 57) 0 12 0 1 208
      masks015 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[208]!.signs[2]! = 1
    rw [holo_signs_code208]
    decide
  · exact Or.inl rfl

theorem holo_row_code208_index003 :
    HoloNaturalRow directData (208 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 208 3 891 (sortPair 14 58) (-1)
  · change directData.holoMaps[208]!.pairNumbers[3]! = 891
    rw [holo_numbers_code208]
    decide
  · exact row_decode_of_list_query directData 891 (sortPair 14 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 58) 8 12 8 1 208
      masks014 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[208]!.signs[3]! = (-1)
    rw [holo_signs_code208]
    decide
  · exact Or.inr rfl

theorem holo_row_code208_index004 :
    HoloNaturalRow directData (208 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 208 4 839 (sortPair 13 59) (-1)
  · change directData.holoMaps[208]!.pairNumbers[4]! = 839
    rw [holo_numbers_code208]
    decide
  · exact row_decode_of_list_query directData 839 (sortPair 13 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 59) 8 4 8 9 208
      masks013 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[208]!.signs[4]! = (-1)
    rw [holo_signs_code208]
    decide
  · exact Or.inr rfl

theorem holo_row_code208_index005 :
    HoloNaturalRow directData (208 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 208 5 732 (sortPair 11 61) (-1)
  · change directData.holoMaps[208]!.pairNumbers[5]! = 732
    rw [holo_numbers_code208]
    decide
  · exact row_decode_of_list_query directData 732 (sortPair 11 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 61) 4 12 4 1 208
      masks011 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[208]!.signs[5]! = (-1)
    rw [holo_signs_code208]
    decide
  · exact Or.inr rfl

theorem holo_row_code208_index006 :
    HoloNaturalRow directData (208 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 208 6 503 (sortPair 7 62) (-1)
  · change directData.holoMaps[208]!.pairNumbers[6]! = 503
    rw [holo_numbers_code208]
    decide
  · exact row_decode_of_list_query directData 503 (sortPair 7 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 62) 4 8 4 5 208
      masks007 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[208]!.signs[6]! = (-1)
    rw [holo_signs_code208]
    decide
  · exact Or.inr rfl

theorem holo_row_code208_index007 :
    HoloNaturalRow directData (208 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 208 7 1985 (sortPair 43 50) (-1)
  · change directData.holoMaps[208]!.pairNumbers[7]! = 1985
    rw [holo_numbers_code208]
    decide
  · exact row_decode_of_list_query directData 1985 (sortPair 43 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 50) 1 4 1 9 208
      masks043 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[208]!.signs[7]! = (-1)
    rw [holo_signs_code208]
    decide
  · exact Or.inr rfl

theorem holo_row_code208_index008 :
    HoloNaturalRow directData (208 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 208 8 1913 (sortPair 40 53) (-1)
  · change directData.holoMaps[208]!.pairNumbers[8]! = 1913
    rw [holo_numbers_code208]
    decide
  · exact row_decode_of_list_query directData 1913 (sortPair 40 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 53) 1 8 1 5 208
      masks040 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[208]!.signs[8]! = (-1)
    rw [holo_signs_code208]
    decide
  · exact Or.inr rfl

theorem holo_rows_code208 :
    ∀ i : Fin ((holoCoordinates directData).gram 208).dimension,
      HoloRowSound directData (208 : Fin 256) i := by
  apply holo_rows_of_natural directData 208 9 holo_dimension_code208
  intro j
  fin_cases j
  · exact holo_row_code208_index000
  · exact holo_row_code208_index001
  · exact holo_row_code208_index002
  · exact holo_row_code208_index003
  · exact holo_row_code208_index004
  · exact holo_row_code208_index005
  · exact holo_row_code208_index006
  · exact holo_row_code208_index007
  · exact holo_row_code208_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
