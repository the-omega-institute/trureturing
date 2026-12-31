/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode023/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code023 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode023/Rows000To008.holo_rows_code023
   digest: Exact holo_rows_code023 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code023Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code023_index000 :
    HoloNaturalRow directData (23 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 23 0 312 (sortPair 4 54) 1
  · change directData.holoMaps[23]!.pairNumbers[0]! = 312
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 312 (sortPair 4 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 54) 4 0 3 1 23
      masks004 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[0]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index001 :
    HoloNaturalRow directData (23 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 23 1 987 (sortPair 16 51) 1
  · change directData.holoMaps[23]!.pairNumbers[1]! = 987
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 987 (sortPair 16 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 51) 2 0 5 1 23
      masks016 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[1]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index002 :
    HoloNaturalRow directData (23 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 23 2 1177 (sortPair 20 47) 1
  · change directData.holoMaps[23]!.pairNumbers[2]! = 1177
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 1177 (sortPair 20 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 47) 6 0 1 1 23
      masks020 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[2]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index003 :
    HoloNaturalRow directData (23 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 23 3 1229 (sortPair 21 53) 1
  · change directData.holoMaps[23]!.pairNumbers[3]! = 1229
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 1229 (sortPair 21 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 53) 6 4 1 5 23
      masks021 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[3]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index004 :
    HoloNaturalRow directData (23 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 23 4 1273 (sortPair 22 52) 1
  · change directData.holoMaps[23]!.pairNumbers[4]! = 1273
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 1273 (sortPair 22 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 52) 2 4 5 5 23
      masks022 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[4]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index005 :
    HoloNaturalRow directData (23 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 23 5 1487 (sortPair 27 56) 1
  · change directData.holoMaps[23]!.pairNumbers[5]! = 1487
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 1487 (sortPair 27 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 56) 6 2 1 3 23
      masks027 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[5]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index006 :
    HoloNaturalRow directData (23 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 23 6 1738 (sortPair 34 55) 1
  · change directData.holoMaps[23]!.pairNumbers[6]! = 1738
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 1738 (sortPair 34 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 55) 4 2 3 3 23
      masks034 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[6]! = 1
    rw [holo_signs_code023]
    decide
  · exact Or.inl rfl

theorem holo_row_code023_index007 :
    HoloNaturalRow directData (23 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 23 7 1950 (sortPair 41 64) (-1)
  · change directData.holoMaps[23]!.pairNumbers[7]! = 1950
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 1950 (sortPair 41 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 64) 5 0 2 1 23
      masks041 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[7]! = (-1)
    rw [holo_signs_code023]
    decide
  · exact Or.inr rfl

theorem holo_row_code023_index008 :
    HoloNaturalRow directData (23 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 23 8 2019 (sortPair 44 61) (-1)
  · change directData.holoMaps[23]!.pairNumbers[8]! = 2019
    rw [holo_numbers_code023]
    decide
  · exact row_decode_of_list_query directData 2019 (sortPair 44 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 61) 3 0 4 1 23
      masks044 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[23]!.signs[8]! = (-1)
    rw [holo_signs_code023]
    decide
  · exact Or.inr rfl

theorem holo_rows_code023 :
    ∀ i : Fin ((holoCoordinates directData).gram 23).dimension,
      HoloRowSound directData (23 : Fin 256) i := by
  apply holo_rows_of_natural directData 23 9 holo_dimension_code023
  intro j
  fin_cases j
  · exact holo_row_code023_index000
  · exact holo_row_code023_index001
  · exact holo_row_code023_index002
  · exact holo_row_code023_index003
  · exact holo_row_code023_index004
  · exact holo_row_code023_index005
  · exact holo_row_code023_index006
  · exact holo_row_code023_index007
  · exact holo_row_code023_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
