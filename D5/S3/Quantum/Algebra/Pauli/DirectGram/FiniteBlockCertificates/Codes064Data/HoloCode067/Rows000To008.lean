/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode067/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code067 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode067/Rows000To008.holo_rows_code067
   digest: Exact holo_rows_code067 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code067Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code067_index000 :
    HoloNaturalRow directData (67 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 67 0 770 (sortPair 12 44) 1
  · change directData.holoMaps[67]!.pairNumbers[0]! = 770
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 770 (sortPair 12 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 44) 0 4 3 0 67
      masks012 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[0]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_row_code067_index001 :
    HoloNaturalRow directData (67 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 67 1 979 (sortPair 16 43) 1
  · change directData.holoMaps[67]!.pairNumbers[1]! = 979
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 979 (sortPair 16 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 43) 2 0 1 4 67
      masks016 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[1]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_row_code067_index002 :
    HoloNaturalRow directData (67 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 67 2 1258 (sortPair 22 37) 1
  · change directData.holoMaps[67]!.pairNumbers[2]! = 1258
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 1258 (sortPair 22 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 37) 2 4 1 0 67
      masks022 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[2]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_row_code067_index003 :
    HoloNaturalRow directData (67 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 67 3 1217 (sortPair 21 41) (-1)
  · change directData.holoMaps[67]!.pairNumbers[3]! = 1217
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 1217 (sortPair 21 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 41) 6 4 5 0 67
      masks021 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[3]! = (-1)
    rw [holo_signs_code067]
    decide
  · exact Or.inr rfl

theorem holo_row_code067_index004 :
    HoloNaturalRow directData (67 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 67 4 1172 (sortPair 20 42) (-1)
  · change directData.holoMaps[67]!.pairNumbers[4]! = 1172
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 1172 (sortPair 20 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 42) 6 0 5 4 67
      masks020 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[4]! = (-1)
    rw [holo_signs_code067]
    decide
  · exact Or.inr rfl

theorem holo_row_code067_index005 :
    HoloNaturalRow directData (67 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 67 5 1554 (sortPair 29 46) 1
  · change directData.holoMaps[67]!.pairNumbers[5]! = 1554
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 1554 (sortPair 29 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 46) 2 6 1 2 67
      masks029 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[5]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_row_code067_index006 :
    HoloNaturalRow directData (67 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 67 6 1791 (sortPair 36 45) 1
  · change directData.holoMaps[67]!.pairNumbers[6]! = 1791
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 1791 (sortPair 36 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 45) 0 6 3 2 67
      masks036 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[6]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_row_code067_index007 :
    HoloNaturalRow directData (67 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 67 7 2184 (sortPair 53 64) 1
  · change directData.holoMaps[67]!.pairNumbers[7]! = 2184
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 2184 (sortPair 53 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 64) 1 5 2 1 67
      masks053 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[7]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_row_code067_index008 :
    HoloNaturalRow directData (67 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 67 8 2196 (sortPair 54 63) 1
  · change directData.holoMaps[67]!.pairNumbers[8]! = 2196
    rw [holo_numbers_code067]
    decide
  · exact row_decode_of_list_query directData 2196 (sortPair 54 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 63) 3 1 0 5 67
      masks054 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[67]!.signs[8]! = 1
    rw [holo_signs_code067]
    decide
  · exact Or.inl rfl

theorem holo_rows_code067 :
    ∀ i : Fin ((holoCoordinates directData).gram 67).dimension,
      HoloRowSound directData (67 : Fin 256) i := by
  apply holo_rows_of_natural directData 67 9 holo_dimension_code067
  intro j
  fin_cases j
  · exact holo_row_code067_index000
  · exact holo_row_code067_index001
  · exact holo_row_code067_index002
  · exact holo_row_code067_index003
  · exact holo_row_code067_index004
  · exact holo_row_code067_index005
  · exact holo_row_code067_index006
  · exact holo_row_code067_index007
  · exact holo_row_code067_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
