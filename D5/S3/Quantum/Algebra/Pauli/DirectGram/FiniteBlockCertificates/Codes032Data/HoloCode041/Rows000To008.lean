/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode041/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code041 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode041/Rows000To008.holo_rows_code041
   digest: Exact holo_rows_code041 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code041Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code041_index000 :
    HoloNaturalRow directData (41 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 41 0 112 (sortPair 1 46) 1
  · change directData.holoMaps[41]!.pairNumbers[0]! = 112
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 112 (sortPair 1 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 46) 8 0 1 2 41
      masks001 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[0]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_row_code041_index001 :
    HoloNaturalRow directData (41 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 41 1 1583 (sortPair 30 38) 1
  · change directData.holoMaps[41]!.pairNumbers[1]! = 1583
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 1583 (sortPair 30 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 38) 0 2 9 0 41
      masks030 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[1]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_row_code041_index002 :
    HoloNaturalRow directData (41 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 41 2 1618 (sortPair 31 37) 1
  · change directData.holoMaps[41]!.pairNumbers[2]! = 1618
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 1618 (sortPair 31 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 37) 8 2 1 0 41
      masks031 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[2]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_row_code041_index003 :
    HoloNaturalRow directData (41 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 41 3 1656 (sortPair 32 40) 1
  · change directData.holoMaps[41]!.pairNumbers[3]! = 1656
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 1656 (sortPair 32 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 40) 8 10 1 8 41
      masks032 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[3]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_row_code041_index004 :
    HoloNaturalRow directData (41 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 41 4 1689 (sortPair 33 39) 1
  · change directData.holoMaps[41]!.pairNumbers[4]! = 1689
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 1689 (sortPair 33 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 39) 0 10 9 8 41
      masks033 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[4]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_row_code041_index005 :
    HoloNaturalRow directData (41 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 41 5 1352 (sortPair 24 44) (-1)
  · change directData.holoMaps[41]!.pairNumbers[5]! = 1352
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 1352 (sortPair 24 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 44) 10 2 3 0 41
      masks024 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[5]! = (-1)
    rw [holo_signs_code041]
    decide
  · exact Or.inr rfl

theorem holo_row_code041_index006 :
    HoloNaturalRow directData (41 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 41 6 1031 (sortPair 17 45) (-1)
  · change directData.holoMaps[41]!.pairNumbers[6]! = 1031
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 1031 (sortPair 17 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 45) 10 0 3 2 41
      masks017 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[6]! = (-1)
    rw [holo_signs_code041]
    decide
  · exact Or.inr rfl

theorem holo_row_code041_index007 :
    HoloNaturalRow directData (41 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 41 7 2106 (sortPair 48 66) 1
  · change directData.holoMaps[41]!.pairNumbers[7]! = 2106
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 2106 (sortPair 48 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 66) 9 1 0 3 41
      masks048 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[7]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_row_code041_index008 :
    HoloNaturalRow directData (41 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 41 8 2214 (sortPair 56 58) 1
  · change directData.holoMaps[41]!.pairNumbers[8]! = 2214
    rw [holo_numbers_code041]
    decide
  · exact row_decode_of_list_query directData 2214 (sortPair 56 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 58) 1 3 8 1 41
      masks056 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[41]!.signs[8]! = 1
    rw [holo_signs_code041]
    decide
  · exact Or.inl rfl

theorem holo_rows_code041 :
    ∀ i : Fin ((holoCoordinates directData).gram 41).dimension,
      HoloRowSound directData (41 : Fin 256) i := by
  apply holo_rows_of_natural directData 41 9 holo_dimension_code041
  intro j
  fin_cases j
  · exact holo_row_code041_index000
  · exact holo_row_code041_index001
  · exact holo_row_code041_index002
  · exact holo_row_code041_index003
  · exact holo_row_code041_index004
  · exact holo_row_code041_index005
  · exact holo_row_code041_index006
  · exact holo_row_code041_index007
  · exact holo_row_code041_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
