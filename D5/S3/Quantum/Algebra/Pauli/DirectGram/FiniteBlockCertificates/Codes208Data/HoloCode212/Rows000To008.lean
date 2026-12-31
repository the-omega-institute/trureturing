/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode212/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code212 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode212/Rows000To008.holo_rows_code212
   digest: Exact holo_rows_code212 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code212Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code212_index000 :
    HoloNaturalRow directData (212 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 212 0 257 (sortPair 3 62) 1
  · change directData.holoMaps[212]!.pairNumbers[0]! = 257
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 257 (sortPair 3 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 62) 0 8 4 5 212
      masks003 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[0]! = 1
    rw [holo_signs_code212]
    decide
  · exact Or.inl rfl

theorem holo_row_code212_index001 :
    HoloNaturalRow directData (212 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 212 1 560 (sortPair 8 60) 1
  · change directData.holoMaps[212]!.pairNumbers[1]! = 560
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 560 (sortPair 8 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 60) 4 4 0 9 212
      masks008 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[1]! = 1
    rw [holo_signs_code212]
    decide
  · exact Or.inl rfl

theorem holo_row_code212_index002 :
    HoloNaturalRow directData (212 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 212 2 728 (sortPair 11 57) 1
  · change directData.holoMaps[212]!.pairNumbers[2]! = 728
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 728 (sortPair 11 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 57) 4 12 0 1 212
      masks011 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[2]! = 1
    rw [holo_signs_code212]
    decide
  · exact Or.inl rfl

theorem holo_row_code212_index003 :
    HoloNaturalRow directData (212 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 212 3 673 (sortPair 10 58) (-1)
  · change directData.holoMaps[212]!.pairNumbers[3]! = 673
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 673 (sortPair 10 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 58) 12 12 8 1 212
      masks010 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[3]! = (-1)
    rw [holo_signs_code212]
    decide
  · exact Or.inr rfl

theorem holo_row_code212_index004 :
    HoloNaturalRow directData (212 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 212 4 617 (sortPair 9 59) (-1)
  · change directData.holoMaps[212]!.pairNumbers[4]! = 617
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 617 (sortPair 9 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 59) 12 4 8 9 212
      masks009 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[4]! = (-1)
    rw [holo_signs_code212]
    decide
  · exact Or.inr rfl

theorem holo_row_code212_index005 :
    HoloNaturalRow directData (212 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 212 5 504 (sortPair 7 63) (-1)
  · change directData.holoMaps[212]!.pairNumbers[5]! = 504
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 504 (sortPair 7 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 63) 4 8 0 5 212
      masks007 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[5]! = (-1)
    rw [holo_signs_code212]
    decide
  · exact Or.inr rfl

theorem holo_row_code212_index006 :
    HoloNaturalRow directData (212 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 212 6 946 (sortPair 15 61) (-1)
  · change directData.holoMaps[212]!.pairNumbers[6]! = 946
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 946 (sortPair 15 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 61) 0 12 4 1 212
      masks015 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[6]! = (-1)
    rw [holo_signs_code212]
    decide
  · exact Or.inr rfl

theorem holo_row_code212_index007 :
    HoloNaturalRow directData (212 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 212 7 1961 (sortPair 42 50) (-1)
  · change directData.holoMaps[212]!.pairNumbers[7]! = 1961
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 1961 (sortPair 42 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 50) 5 4 1 9 212
      masks042 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[7]! = (-1)
    rw [holo_signs_code212]
    decide
  · exact Or.inr rfl

theorem holo_row_code212_index008 :
    HoloNaturalRow directData (212 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 212 8 1912 (sortPair 40 52) (-1)
  · change directData.holoMaps[212]!.pairNumbers[8]! = 1912
    rw [holo_numbers_code212]
    decide
  · exact row_decode_of_list_query directData 1912 (sortPair 40 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 52) 1 8 5 5 212
      masks040 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[212]!.signs[8]! = (-1)
    rw [holo_signs_code212]
    decide
  · exact Or.inr rfl

theorem holo_rows_code212 :
    ∀ i : Fin ((holoCoordinates directData).gram 212).dimension,
      HoloRowSound directData (212 : Fin 256) i := by
  apply holo_rows_of_natural directData 212 9 holo_dimension_code212
  intro j
  fin_cases j
  · exact holo_row_code212_index000
  · exact holo_row_code212_index001
  · exact holo_row_code212_index002
  · exact holo_row_code212_index003
  · exact holo_row_code212_index004
  · exact holo_row_code212_index005
  · exact holo_row_code212_index006
  · exact holo_row_code212_index007
  · exact holo_row_code212_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
