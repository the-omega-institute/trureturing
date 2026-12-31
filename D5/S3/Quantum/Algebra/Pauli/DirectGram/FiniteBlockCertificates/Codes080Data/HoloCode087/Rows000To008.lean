/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode087/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code087 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode087/Rows000To008.holo_rows_code087
   digest: Exact holo_rows_code087 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code087Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code087_index000 :
    HoloNaturalRow directData (87 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 87 0 554 (sortPair 8 54) 1
  · change directData.holoMaps[87]!.pairNumbers[0]! = 554
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 554 (sortPair 8 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 54) 4 4 3 1 87
      masks008 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[0]! = 1
    rw [holo_signs_code087]
    decide
  · exact Or.inl rfl

theorem holo_row_code087_index001 :
    HoloNaturalRow directData (87 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 87 1 988 (sortPair 16 52) 1
  · change directData.holoMaps[87]!.pairNumbers[1]! = 988
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 988 (sortPair 16 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 52) 2 0 5 5 87
      masks016 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[1]! = 1
    rw [holo_signs_code087]
    decide
  · exact Or.inl rfl

theorem holo_row_code087_index002 :
    HoloNaturalRow directData (87 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 87 2 1223 (sortPair 21 47) 1
  · change directData.holoMaps[87]!.pairNumbers[2]! = 1223
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 1223 (sortPair 21 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 47) 6 4 1 1 87
      masks021 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[2]! = 1
    rw [holo_signs_code087]
    decide
  · exact Or.inl rfl

theorem holo_row_code087_index003 :
    HoloNaturalRow directData (87 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 87 3 1183 (sortPair 20 53) (-1)
  · change directData.holoMaps[87]!.pairNumbers[3]! = 1183
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 1183 (sortPair 20 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 53) 6 0 1 5 87
      masks020 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[3]! = (-1)
    rw [holo_signs_code087]
    decide
  · exact Or.inr rfl

theorem holo_row_code087_index004 :
    HoloNaturalRow directData (87 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 87 4 1272 (sortPair 22 51) (-1)
  · change directData.holoMaps[87]!.pairNumbers[4]! = 1272
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 1272 (sortPair 22 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 51) 2 4 5 1 87
      masks022 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[4]! = (-1)
    rw [holo_signs_code087]
    decide
  · exact Or.inr rfl

theorem holo_row_code087_index005 :
    HoloNaturalRow directData (87 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 87 5 1526 (sortPair 28 56) 1
  · change directData.holoMaps[87]!.pairNumbers[5]! = 1526
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 1526 (sortPair 28 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 56) 6 6 1 3 87
      masks028 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[5]! = 1
    rw [holo_signs_code087]
    decide
  · exact Or.inl rfl

theorem holo_row_code087_index006 :
    HoloNaturalRow directData (87 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 87 6 1770 (sortPair 35 55) 1
  · change directData.holoMaps[87]!.pairNumbers[6]! = 1770
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 1770 (sortPair 35 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 55) 4 6 3 3 87
      masks035 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[6]! = 1
    rw [holo_signs_code087]
    decide
  · exact Or.inl rfl

theorem holo_row_code087_index007 :
    HoloNaturalRow directData (87 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 87 7 1975 (sortPair 42 64) (-1)
  · change directData.holoMaps[87]!.pairNumbers[7]! = 1975
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 1975 (sortPair 42 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 64) 5 4 2 1 87
      masks042 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[7]! = (-1)
    rw [holo_signs_code087]
    decide
  · exact Or.inr rfl

theorem holo_row_code087_index008 :
    HoloNaturalRow directData (87 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 87 8 2020 (sortPair 44 62) (-1)
  · change directData.holoMaps[87]!.pairNumbers[8]! = 2020
    rw [holo_numbers_code087]
    decide
  · exact row_decode_of_list_query directData 2020 (sortPair 44 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 62) 3 0 4 5 87
      masks044 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[87]!.signs[8]! = (-1)
    rw [holo_signs_code087]
    decide
  · exact Or.inr rfl

theorem holo_rows_code087 :
    ∀ i : Fin ((holoCoordinates directData).gram 87).dimension,
      HoloRowSound directData (87 : Fin 256) i := by
  apply holo_rows_of_natural directData 87 9 holo_dimension_code087
  intro j
  fin_cases j
  · exact holo_row_code087_index000
  · exact holo_row_code087_index001
  · exact holo_row_code087_index002
  · exact holo_row_code087_index003
  · exact holo_row_code087_index004
  · exact holo_row_code087_index005
  · exact holo_row_code087_index006
  · exact holo_row_code087_index007
  · exact holo_row_code087_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
