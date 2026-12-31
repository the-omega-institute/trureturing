/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode137/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code137 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode137/Rows000To013.holo_rows_code137
   digest: Exact holo_rows_code137 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code137Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code137_index000 :
    HoloNaturalRow directData (137 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 137 0 39 (sortPair 0 39) 1
  · change directData.holoMaps[137]!.pairNumbers[0]! = 39
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 39 (sortPair 0 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 39) 0 0 9 8 137
      masks000 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[0]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index001 :
    HoloNaturalRow directData (137 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 137 1 168 (sortPair 2 37) 1
  · change directData.holoMaps[137]!.pairNumbers[1]! = 168
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 168 (sortPair 2 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 37) 8 8 1 0 137
      masks002 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[1]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index002 :
    HoloNaturalRow directData (137 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 137 2 422 (sortPair 6 41) 1
  · change directData.holoMaps[137]!.pairNumbers[2]! = 422
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 422 (sortPair 6 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 41) 12 8 5 0 137
      masks006 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[2]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index003 :
    HoloNaturalRow directData (137 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 137 3 657 (sortPair 10 42) 1
  · change directData.holoMaps[137]!.pairNumbers[3]! = 657
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 657 (sortPair 10 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 42) 12 12 5 4 137
      masks010 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[3]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index004 :
    HoloNaturalRow directData (137 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 137 4 876 (sortPair 14 43) 1
  · change directData.holoMaps[137]!.pairNumbers[4]! = 876
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 876 (sortPair 14 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 43) 8 12 1 4 137
      masks014 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[4]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index005 :
    HoloNaturalRow directData (137 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 137 5 1079 (sortPair 18 44) 1
  · change directData.holoMaps[137]!.pairNumbers[5]! = 1079
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 1079 (sortPair 18 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 44) 10 8 3 0 137
      masks018 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[5]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index006 :
    HoloNaturalRow directData (137 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 137 6 1395 (sortPair 25 45) 1
  · change directData.holoMaps[137]!.pairNumbers[6]! = 1395
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 1395 (sortPair 25 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 45) 10 10 3 2 137
      masks025 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[6]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index007 :
    HoloNaturalRow directData (137 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 137 7 1662 (sortPair 32 46) 1
  · change directData.holoMaps[137]!.pairNumbers[7]! = 1662
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 1662 (sortPair 32 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 46) 8 10 1 2 137
      masks032 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[7]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index008 :
    HoloNaturalRow directData (137 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 137 8 106 (sortPair 1 40) (-1)
  · change directData.holoMaps[137]!.pairNumbers[8]! = 106
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 106 (sortPair 1 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 40) 8 0 1 8 137
      masks001 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[8]! = (-1)
    rw [holo_signs_code137]
    decide
  · exact Or.inr rfl

theorem holo_row_code137_index009 :
    HoloNaturalRow directData (137 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 137 9 233 (sortPair 3 38) (-1)
  · change directData.holoMaps[137]!.pairNumbers[9]! = 233
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 233 (sortPair 3 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 38) 0 8 9 0 137
      masks003 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[9]! = (-1)
    rw [holo_signs_code137]
    decide
  · exact Or.inr rfl

theorem holo_row_code137_index010 :
    HoloNaturalRow directData (137 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 137 10 2080 (sortPair 47 59) 1
  · change directData.holoMaps[137]!.pairNumbers[10]! = 2080
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 2080 (sortPair 47 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 59) 1 1 8 9 137
      masks047 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[10]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index011 :
    HoloNaturalRow directData (137 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 137 11 2115 (sortPair 49 57) 1
  · change directData.holoMaps[137]!.pairNumbers[11]! = 2115
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 2115 (sortPair 49 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 57) 9 9 0 1 137
      masks049 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[11]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index012 :
    HoloNaturalRow directData (137 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 137 12 2100 (sortPair 48 60) (-1)
  · change directData.holoMaps[137]!.pairNumbers[12]! = 2100
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 2100 (sortPair 48 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 60) 9 1 0 9 137
      masks048 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[12]! = (-1)
    rw [holo_signs_code137]
    decide
  · exact Or.inr rfl

theorem holo_row_code137_index013 :
    HoloNaturalRow directData (137 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 137 13 2133 (sortPair 50 58) (-1)
  · change directData.holoMaps[137]!.pairNumbers[13]! = 2133
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 2133 (sortPair 50 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 58) 1 9 8 1 137
      masks050 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[13]! = (-1)
    rw [holo_signs_code137]
    decide
  · exact Or.inr rfl

theorem holo_rows_code137 :
    ∀ i : Fin ((holoCoordinates directData).gram 137).dimension,
      HoloRowSound directData (137 : Fin 256) i := by
  apply holo_rows_of_natural directData 137 14 holo_dimension_code137
  intro j
  fin_cases j
  · exact holo_row_code137_index000
  · exact holo_row_code137_index001
  · exact holo_row_code137_index002
  · exact holo_row_code137_index003
  · exact holo_row_code137_index004
  · exact holo_row_code137_index005
  · exact holo_row_code137_index006
  · exact holo_row_code137_index007
  · exact holo_row_code137_index008
  · exact holo_row_code137_index009
  · exact holo_row_code137_index010
  · exact holo_row_code137_index011
  · exact holo_row_code137_index012
  · exact holo_row_code137_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
