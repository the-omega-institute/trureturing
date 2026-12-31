/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode117/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code117 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode117/Rows000To008.holo_rows_code117
   digest: Exact holo_rows_code117 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code117Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code117_index000 :
    HoloNaturalRow directData (117 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 117 0 556 (sortPair 8 56) 1
  · change directData.holoMaps[117]!.pairNumbers[0]! = 556
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 556 (sortPair 8 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 56) 4 4 1 3 117
      masks008 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[0]! = 1
    rw [holo_signs_code117]
    decide
  · exact Or.inl rfl

theorem holo_row_code117_index001 :
    HoloNaturalRow directData (117 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 117 1 1597 (sortPair 30 52) 1
  · change directData.holoMaps[117]!.pairNumbers[1]! = 1597
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1597 (sortPair 30 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 52) 0 2 5 5 117
      masks030 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[1]! = 1
    rw [holo_signs_code117]
    decide
  · exact Or.inl rfl

theorem holo_row_code117_index002 :
    HoloNaturalRow directData (117 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 117 2 1762 (sortPair 35 47) 1
  · change directData.holoMaps[117]!.pairNumbers[2]! = 1762
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1762 (sortPair 35 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 47) 4 6 1 1 117
      masks035 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[2]! = 1
    rw [holo_signs_code117]
    decide
  · exact Or.inl rfl

theorem holo_row_code117_index003 :
    HoloNaturalRow directData (117 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 117 3 1736 (sortPair 34 53) (-1)
  · change directData.holoMaps[117]!.pairNumbers[3]! = 1736
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1736 (sortPair 34 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 53) 4 2 1 5 117
      masks034 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[3]! = (-1)
    rw [holo_signs_code117]
    decide
  · exact Or.inr rfl

theorem holo_row_code117_index004 :
    HoloNaturalRow directData (117 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 117 4 1797 (sortPair 36 51) (-1)
  · change directData.holoMaps[117]!.pairNumbers[4]! = 1797
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1797 (sortPair 36 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 51) 0 6 5 1 117
      masks036 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[4]! = (-1)
    rw [holo_signs_code117]
    decide
  · exact Or.inr rfl

theorem holo_row_code117_index005 :
    HoloNaturalRow directData (117 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 117 5 1524 (sortPair 28 54) (-1)
  · change directData.holoMaps[117]!.pairNumbers[5]! = 1524
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1524 (sortPair 28 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 54) 6 6 3 1 117
      masks028 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[5]! = (-1)
    rw [holo_signs_code117]
    decide
  · exact Or.inr rfl

theorem holo_row_code117_index006 :
    HoloNaturalRow directData (117 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 117 6 1231 (sortPair 21 55) (-1)
  · change directData.holoMaps[117]!.pairNumbers[6]! = 1231
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1231 (sortPair 21 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 55) 6 4 3 3 117
      masks021 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[6]! = (-1)
    rw [holo_signs_code117]
    decide
  · exact Or.inr rfl

theorem holo_row_code117_index007 :
    HoloNaturalRow directData (117 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 117 7 1977 (sortPair 42 66) (-1)
  · change directData.holoMaps[117]!.pairNumbers[7]! = 1977
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 1977 (sortPair 42 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 66) 5 4 0 3 117
      masks042 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[7]! = (-1)
    rw [holo_signs_code117]
    decide
  · exact Or.inr rfl

theorem holo_row_code117_index008 :
    HoloNaturalRow directData (117 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 117 8 2063 (sortPair 46 62) (-1)
  · change directData.holoMaps[117]!.pairNumbers[8]! = 2063
    rw [holo_numbers_code117]
    decide
  · exact row_decode_of_list_query directData 2063 (sortPair 46 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 62) 1 2 4 5 117
      masks046 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[117]!.signs[8]! = (-1)
    rw [holo_signs_code117]
    decide
  · exact Or.inr rfl

theorem holo_rows_code117 :
    ∀ i : Fin ((holoCoordinates directData).gram 117).dimension,
      HoloRowSound directData (117 : Fin 256) i := by
  apply holo_rows_of_natural directData 117 9 holo_dimension_code117
  intro j
  fin_cases j
  · exact holo_row_code117_index000
  · exact holo_row_code117_index001
  · exact holo_row_code117_index002
  · exact holo_row_code117_index003
  · exact holo_row_code117_index004
  · exact holo_row_code117_index005
  · exact holo_row_code117_index006
  · exact holo_row_code117_index007
  · exact holo_row_code117_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
