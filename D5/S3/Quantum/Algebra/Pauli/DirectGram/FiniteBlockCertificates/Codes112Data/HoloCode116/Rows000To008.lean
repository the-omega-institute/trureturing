/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode116/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code116 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode116/Rows000To008.holo_rows_code116
   digest: Exact holo_rows_code116 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code116Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code116_index000 :
    HoloNaturalRow directData (116 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 116 0 566 (sortPair 8 66) 1
  · change directData.holoMaps[116]!.pairNumbers[0]! = 566
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 566 (sortPair 8 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 66) 4 4 0 3 116
      masks008 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[0]! = 1
    rw [holo_signs_code116]
    decide
  · exact Or.inl rfl

theorem holo_row_code116_index001 :
    HoloNaturalRow directData (116 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 116 1 1607 (sortPair 30 62) 1
  · change directData.holoMaps[116]!.pairNumbers[1]! = 1607
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1607 (sortPair 30 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 62) 0 2 4 5 116
      masks030 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[1]! = 1
    rw [holo_signs_code116]
    decide
  · exact Or.inl rfl

theorem holo_row_code116_index002 :
    HoloNaturalRow directData (116 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 116 2 1772 (sortPair 35 57) 1
  · change directData.holoMaps[116]!.pairNumbers[2]! = 1772
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1772 (sortPair 35 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 57) 4 6 0 1 116
      masks035 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[2]! = 1
    rw [holo_signs_code116]
    decide
  · exact Or.inl rfl

theorem holo_row_code116_index003 :
    HoloNaturalRow directData (116 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 116 3 1746 (sortPair 34 63) (-1)
  · change directData.holoMaps[116]!.pairNumbers[3]! = 1746
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1746 (sortPair 34 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 63) 4 2 0 5 116
      masks034 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[3]! = (-1)
    rw [holo_signs_code116]
    decide
  · exact Or.inr rfl

theorem holo_row_code116_index004 :
    HoloNaturalRow directData (116 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 116 4 1807 (sortPair 36 61) (-1)
  · change directData.holoMaps[116]!.pairNumbers[4]! = 1807
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1807 (sortPair 36 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 61) 0 6 4 1 116
      masks036 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[4]! = (-1)
    rw [holo_signs_code116]
    decide
  · exact Or.inr rfl

theorem holo_row_code116_index005 :
    HoloNaturalRow directData (116 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 116 5 1534 (sortPair 28 64) (-1)
  · change directData.holoMaps[116]!.pairNumbers[5]! = 1534
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1534 (sortPair 28 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 64) 6 6 2 1 116
      masks028 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[5]! = (-1)
    rw [holo_signs_code116]
    decide
  · exact Or.inr rfl

theorem holo_row_code116_index006 :
    HoloNaturalRow directData (116 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 116 6 1241 (sortPair 21 65) (-1)
  · change directData.holoMaps[116]!.pairNumbers[6]! = 1241
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1241 (sortPair 21 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 65) 6 4 2 3 116
      masks021 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[6]! = (-1)
    rw [holo_signs_code116]
    decide
  · exact Or.inr rfl

theorem holo_row_code116_index007 :
    HoloNaturalRow directData (116 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 116 7 2053 (sortPair 46 52) (-1)
  · change directData.holoMaps[116]!.pairNumbers[7]! = 2053
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 2053 (sortPair 46 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 52) 1 2 5 5 116
      masks046 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[7]! = (-1)
    rw [holo_signs_code116]
    decide
  · exact Or.inr rfl

theorem holo_row_code116_index008 :
    HoloNaturalRow directData (116 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 116 8 1967 (sortPair 42 56) (-1)
  · change directData.holoMaps[116]!.pairNumbers[8]! = 1967
    rw [holo_numbers_code116]
    decide
  · exact row_decode_of_list_query directData 1967 (sortPair 42 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 56) 5 4 1 3 116
      masks042 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[116]!.signs[8]! = (-1)
    rw [holo_signs_code116]
    decide
  · exact Or.inr rfl

theorem holo_rows_code116 :
    ∀ i : Fin ((holoCoordinates directData).gram 116).dimension,
      HoloRowSound directData (116 : Fin 256) i := by
  apply holo_rows_of_natural directData 116 9 holo_dimension_code116
  intro j
  fin_cases j
  · exact holo_row_code116_index000
  · exact holo_row_code116_index001
  · exact holo_row_code116_index002
  · exact holo_row_code116_index003
  · exact holo_row_code116_index004
  · exact holo_row_code116_index005
  · exact holo_row_code116_index006
  · exact holo_row_code116_index007
  · exact holo_row_code116_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
