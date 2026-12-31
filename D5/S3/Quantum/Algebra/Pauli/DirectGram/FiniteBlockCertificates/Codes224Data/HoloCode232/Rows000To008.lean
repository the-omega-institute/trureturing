/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode232/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code232 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode232/Rows000To008.holo_rows_code232
   digest: Exact holo_rows_code232 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code232Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code232_index000 :
    HoloNaturalRow directData (232 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 232 0 167 (sortPair 2 36) 1
  · change directData.holoMaps[232]!.pairNumbers[0]! = 167
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 167 (sortPair 2 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 36) 8 8 0 6 232
      masks002 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[0]! = 1
    rw [holo_signs_code232]
    decide
  · exact Or.inl rfl

theorem holo_row_code232_index001 :
    HoloNaturalRow directData (232 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 232 1 758 (sortPair 12 32) 1
  · change directData.holoMaps[232]!.pairNumbers[1]! = 758
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 758 (sortPair 12 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 32) 0 4 8 10 232
      masks012 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[1]! = 1
    rw [holo_signs_code232]
    decide
  · exact Or.inl rfl

theorem holo_row_code232_index002 :
    HoloNaturalRow directData (232 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 232 2 863 (sortPair 14 30) 1
  · change directData.holoMaps[232]!.pairNumbers[2]! = 863
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 863 (sortPair 14 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 30) 8 12 0 2 232
      masks014 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[2]! = 1
    rw [holo_signs_code232]
    decide
  · exact Or.inl rfl

theorem holo_row_code232_index003 :
    HoloNaturalRow directData (232 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 232 3 813 (sortPair 13 33) (-1)
  · change directData.holoMaps[232]!.pairNumbers[3]! = 813
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 813 (sortPair 13 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 33) 8 4 0 10 232
      masks013 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[3]! = (-1)
    rw [holo_signs_code232]
    decide
  · exact Or.inr rfl

theorem holo_row_code232_index004 :
    HoloNaturalRow directData (232 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 232 4 916 (sortPair 15 31) (-1)
  · change directData.holoMaps[232]!.pairNumbers[4]! = 916
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 916 (sortPair 15 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 31) 0 12 8 2 232
      masks015 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[4]! = (-1)
    rw [holo_signs_code232]
    decide
  · exact Or.inr rfl

theorem holo_row_code232_index005 :
    HoloNaturalRow directData (232 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 232 5 649 (sortPair 10 34) (-1)
  · change directData.holoMaps[232]!.pairNumbers[5]! = 649
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 649 (sortPair 10 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 34) 12 12 4 2 232
      masks010 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[5]! = (-1)
    rw [holo_signs_code232]
    decide
  · exact Or.inr rfl

theorem holo_row_code232_index006 :
    HoloNaturalRow directData (232 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 232 6 416 (sortPair 6 35) (-1)
  · change directData.holoMaps[232]!.pairNumbers[6]! = 416
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 416 (sortPair 6 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 35) 12 8 4 6 232
      masks006 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[6]! = (-1)
    rw [holo_signs_code232]
    decide
  · exact Or.inr rfl

theorem holo_row_code232_index007 :
    HoloNaturalRow directData (232 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 232 7 1246 (sortPair 22 25) (-1)
  · change directData.holoMaps[232]!.pairNumbers[7]! = 1246
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 1246 (sortPair 22 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 25) 2 4 10 10 232
      masks022 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[7]! = (-1)
    rw [holo_signs_code232]
    decide
  · exact Or.inr rfl

theorem holo_row_code232_index008 :
    HoloNaturalRow directData (232 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 232 8 1064 (sortPair 18 29) (-1)
  · change directData.holoMaps[232]!.pairNumbers[8]! = 1064
    rw [holo_numbers_code232]
    decide
  · exact row_decode_of_list_query directData 1064 (sortPair 18 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 29) 10 8 2 6 232
      masks018 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[232]!.signs[8]! = (-1)
    rw [holo_signs_code232]
    decide
  · exact Or.inr rfl

theorem holo_rows_code232 :
    ∀ i : Fin ((holoCoordinates directData).gram 232).dimension,
      HoloRowSound directData (232 : Fin 256) i := by
  apply holo_rows_of_natural directData 232 9 holo_dimension_code232
  intro j
  fin_cases j
  · exact holo_row_code232_index000
  · exact holo_row_code232_index001
  · exact holo_row_code232_index002
  · exact holo_row_code232_index003
  · exact holo_row_code232_index004
  · exact holo_row_code232_index005
  · exact holo_row_code232_index006
  · exact holo_row_code232_index007
  · exact holo_row_code232_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
