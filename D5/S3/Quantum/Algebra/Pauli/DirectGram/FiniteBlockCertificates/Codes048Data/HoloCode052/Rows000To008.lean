/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode052/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code052 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode052/Rows000To008.holo_rows_code052
   digest: Exact holo_rows_code052 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code052Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code052_index000 :
    HoloNaturalRow directData (52 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 52 0 324 (sortPair 4 66) 1
  · change directData.holoMaps[52]!.pairNumbers[0]! = 324
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 324 (sortPair 4 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 66) 4 0 0 3 52
      masks004 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[0]! = 1
    rw [holo_signs_code052]
    decide
  · exact Or.inl rfl

theorem holo_row_code052_index001 :
    HoloNaturalRow directData (52 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 52 1 1606 (sortPair 30 61) 1
  · change directData.holoMaps[52]!.pairNumbers[1]! = 1606
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1606 (sortPair 30 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 61) 0 2 4 1 52
      masks030 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[1]! = 1
    rw [holo_signs_code052]
    decide
  · exact Or.inl rfl

theorem holo_row_code052_index002 :
    HoloNaturalRow directData (52 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 52 2 1740 (sortPair 34 57) 1
  · change directData.holoMaps[52]!.pairNumbers[2]! = 1740
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1740 (sortPair 34 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 57) 4 2 0 1 52
      masks034 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[2]! = 1
    rw [holo_signs_code052]
    decide
  · exact Or.inl rfl

theorem holo_row_code052_index003 :
    HoloNaturalRow directData (52 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 52 3 1778 (sortPair 35 63) 1
  · change directData.holoMaps[52]!.pairNumbers[3]! = 1778
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1778 (sortPair 35 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 63) 4 6 0 5 52
      masks035 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[3]! = 1
    rw [holo_signs_code052]
    decide
  · exact Or.inl rfl

theorem holo_row_code052_index004 :
    HoloNaturalRow directData (52 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 52 4 1808 (sortPair 36 62) 1
  · change directData.holoMaps[52]!.pairNumbers[4]! = 1808
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1808 (sortPair 36 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 62) 0 6 4 5 52
      masks036 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[4]! = 1
    rw [holo_signs_code052]
    decide
  · exact Or.inl rfl

theorem holo_row_code052_index005 :
    HoloNaturalRow directData (52 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 52 5 1495 (sortPair 27 64) (-1)
  · change directData.holoMaps[52]!.pairNumbers[5]! = 1495
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1495 (sortPair 27 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 64) 6 2 2 1 52
      masks027 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[5]! = (-1)
    rw [holo_signs_code052]
    decide
  · exact Or.inr rfl

theorem holo_row_code052_index006 :
    HoloNaturalRow directData (52 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 52 6 1195 (sortPair 20 65) (-1)
  · change directData.holoMaps[52]!.pairNumbers[6]! = 1195
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1195 (sortPair 20 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 65) 6 0 2 3 52
      masks020 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[6]! = (-1)
    rw [holo_signs_code052]
    decide
  · exact Or.inr rfl

theorem holo_row_code052_index007 :
    HoloNaturalRow directData (52 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 52 7 2052 (sortPair 46 51) (-1)
  · change directData.holoMaps[52]!.pairNumbers[7]! = 2052
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 2052 (sortPair 46 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 51) 1 2 5 1 52
      masks046 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[7]! = (-1)
    rw [holo_signs_code052]
    decide
  · exact Or.inr rfl

theorem holo_row_code052_index008 :
    HoloNaturalRow directData (52 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 52 8 1942 (sortPair 41 56) (-1)
  · change directData.holoMaps[52]!.pairNumbers[8]! = 1942
    rw [holo_numbers_code052]
    decide
  · exact row_decode_of_list_query directData 1942 (sortPair 41 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 56) 5 0 1 3 52
      masks041 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[52]!.signs[8]! = (-1)
    rw [holo_signs_code052]
    decide
  · exact Or.inr rfl

theorem holo_rows_code052 :
    ∀ i : Fin ((holoCoordinates directData).gram 52).dimension,
      HoloRowSound directData (52 : Fin 256) i := by
  apply holo_rows_of_natural directData 52 9 holo_dimension_code052
  intro j
  fin_cases j
  · exact holo_row_code052_index000
  · exact holo_row_code052_index001
  · exact holo_row_code052_index002
  · exact holo_row_code052_index003
  · exact holo_row_code052_index004
  · exact holo_row_code052_index005
  · exact holo_row_code052_index006
  · exact holo_row_code052_index007
  · exact holo_row_code052_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
