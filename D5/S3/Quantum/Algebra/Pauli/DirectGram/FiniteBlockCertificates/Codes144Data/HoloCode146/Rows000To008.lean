/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode146/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code146 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode146/Rows000To008.holo_rows_code146
   digest: Exact holo_rows_code146 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code146Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code146_index000 :
    HoloNaturalRow directData (146 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 146 0 259 (sortPair 3 64) 1
  · change directData.holoMaps[146]!.pairNumbers[0]! = 259
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 259 (sortPair 3 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 64) 0 8 2 1 146
      masks003 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[0]! = 1
    rw [holo_signs_code146]
    decide
  · exact Or.inl rfl

theorem holo_row_code146_index001 :
    HoloNaturalRow directData (146 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 146 1 996 (sortPair 16 60) 1
  · change directData.holoMaps[146]!.pairNumbers[1]! = 996
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 996 (sortPair 16 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 60) 2 0 0 9 146
      masks016 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[1]! = 1
    rw [holo_signs_code146]
    decide
  · exact Or.inl rfl

theorem holo_row_code146_index002 :
    HoloNaturalRow directData (146 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 146 2 1140 (sortPair 19 57) 1
  · change directData.holoMaps[146]!.pairNumbers[2]! = 1140
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 1140 (sortPair 19 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 57) 2 8 0 1 146
      masks019 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[2]! = 1
    rw [holo_signs_code146]
    decide
  · exact Or.inl rfl

theorem holo_row_code146_index003 :
    HoloNaturalRow directData (146 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 146 3 1093 (sortPair 18 58) (-1)
  · change directData.holoMaps[146]!.pairNumbers[3]! = 1093
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 1093 (sortPair 18 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 58) 10 8 8 1 146
      masks018 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[3]! = (-1)
    rw [holo_signs_code146]
    decide
  · exact Or.inr rfl

theorem holo_row_code146_index004 :
    HoloNaturalRow directData (146 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 146 4 1045 (sortPair 17 59) (-1)
  · change directData.holoMaps[146]!.pairNumbers[4]! = 1045
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 1045 (sortPair 17 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 59) 10 0 8 9 146
      masks017 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[4]! = (-1)
    rw [holo_signs_code146]
    decide
  · exact Or.inr rfl

theorem holo_row_code146_index005 :
    HoloNaturalRow directData (146 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 146 5 1457 (sortPair 26 66) 1
  · change directData.holoMaps[146]!.pairNumbers[5]! = 1457
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 1457 (sortPair 26 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 66) 2 10 0 3 146
      masks026 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[5]! = 1
    rw [holo_signs_code146]
    decide
  · exact Or.inl rfl

theorem holo_row_code146_index006 :
    HoloNaturalRow directData (146 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 146 6 1715 (sortPair 33 65) 1
  · change directData.holoMaps[146]!.pairNumbers[6]! = 1715
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 1715 (sortPair 33 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 65) 0 10 2 3 146
      masks033 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[6]! = 1
    rw [holo_signs_code146]
    decide
  · exact Or.inl rfl

theorem holo_row_code146_index007 :
    HoloNaturalRow directData (146 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 146 7 2008 (sortPair 44 50) (-1)
  · change directData.holoMaps[146]!.pairNumbers[7]! = 2008
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 2008 (sortPair 44 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 50) 3 0 1 9 146
      masks044 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[7]! = (-1)
    rw [holo_signs_code146]
    decide
  · exact Or.inr rfl

theorem holo_row_code146_index008 :
    HoloNaturalRow directData (146 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 146 8 1914 (sortPair 40 54) (-1)
  · change directData.holoMaps[146]!.pairNumbers[8]! = 1914
    rw [holo_numbers_code146]
    decide
  · exact row_decode_of_list_query directData 1914 (sortPair 40 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 54) 1 8 3 1 146
      masks040 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[146]!.signs[8]! = (-1)
    rw [holo_signs_code146]
    decide
  · exact Or.inr rfl

theorem holo_rows_code146 :
    ∀ i : Fin ((holoCoordinates directData).gram 146).dimension,
      HoloRowSound directData (146 : Fin 256) i := by
  apply holo_rows_of_natural directData 146 9 holo_dimension_code146
  intro j
  fin_cases j
  · exact holo_row_code146_index000
  · exact holo_row_code146_index001
  · exact holo_row_code146_index002
  · exact holo_row_code146_index003
  · exact holo_row_code146_index004
  · exact holo_row_code146_index005
  · exact holo_row_code146_index006
  · exact holo_row_code146_index007
  · exact holo_row_code146_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
