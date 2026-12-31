/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode097/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code097 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode097/Rows000To008.holo_rows_code097
   digest: Exact holo_rows_code097 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code097Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code097_index000 :
    HoloNaturalRow directData (97 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 97 0 772 (sortPair 12 46) 1
  · change directData.holoMaps[97]!.pairNumbers[0]! = 772
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 772 (sortPair 12 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 46) 0 4 1 2 97
      masks012 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[0]! = 1
    rw [holo_signs_code097]
    decide
  · exact Or.inl rfl

theorem holo_row_code097_index001 :
    HoloNaturalRow directData (97 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 97 1 1588 (sortPair 30 43) 1
  · change directData.holoMaps[97]!.pairNumbers[1]! = 1588
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 1588 (sortPair 30 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 43) 0 2 1 4 97
      masks030 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[1]! = 1
    rw [holo_signs_code097]
    decide
  · exact Or.inl rfl

theorem holo_row_code097_index002 :
    HoloNaturalRow directData (97 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 97 2 1783 (sortPair 36 37) 1
  · change directData.holoMaps[97]!.pairNumbers[2]! = 1783
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 1783 (sortPair 36 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 37) 0 6 1 0 97
      masks036 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[2]! = 1
    rw [holo_signs_code097]
    decide
  · exact Or.inl rfl

theorem holo_row_code097_index003 :
    HoloNaturalRow directData (97 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 97 3 1756 (sortPair 35 41) (-1)
  · change directData.holoMaps[97]!.pairNumbers[3]! = 1756
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 1756 (sortPair 35 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 41) 4 6 5 0 97
      masks035 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[3]! = (-1)
    rw [holo_signs_code097]
    decide
  · exact Or.inr rfl

theorem holo_row_code097_index004 :
    HoloNaturalRow directData (97 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 97 4 1725 (sortPair 34 42) (-1)
  · change directData.holoMaps[97]!.pairNumbers[4]! = 1725
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 1725 (sortPair 34 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 42) 4 2 5 4 97
      masks034 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[4]! = (-1)
    rw [holo_signs_code097]
    decide
  · exact Or.inr rfl

theorem holo_row_code097_index005 :
    HoloNaturalRow directData (97 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 97 5 1552 (sortPair 29 44) (-1)
  · change directData.holoMaps[97]!.pairNumbers[5]! = 1552
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 1552 (sortPair 29 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 44) 2 6 3 0 97
      masks029 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[5]! = (-1)
    rw [holo_signs_code097]
    decide
  · exact Or.inr rfl

theorem holo_row_code097_index006 :
    HoloNaturalRow directData (97 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 97 6 1266 (sortPair 22 45) (-1)
  · change directData.holoMaps[97]!.pairNumbers[6]! = 1266
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 1266 (sortPair 22 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 45) 2 4 3 2 97
      masks022 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[6]! = (-1)
    rw [holo_signs_code097]
    decide
  · exact Or.inr rfl

theorem holo_row_code097_index007 :
    HoloNaturalRow directData (97 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 97 7 2186 (sortPair 53 66) 1
  · change directData.holoMaps[97]!.pairNumbers[7]! = 2186
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 2186 (sortPair 53 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 66) 1 5 0 3 97
      masks053 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[7]! = 1
    rw [holo_signs_code097]
    decide
  · exact Or.inl rfl

theorem holo_row_code097_index008 :
    HoloNaturalRow directData (97 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 97 8 2219 (sortPair 56 63) 1
  · change directData.holoMaps[97]!.pairNumbers[8]! = 2219
    rw [holo_numbers_code097]
    decide
  · exact row_decode_of_list_query directData 2219 (sortPair 56 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 63) 1 3 0 5 97
      masks056 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[97]!.signs[8]! = 1
    rw [holo_signs_code097]
    decide
  · exact Or.inl rfl

theorem holo_rows_code097 :
    ∀ i : Fin ((holoCoordinates directData).gram 97).dimension,
      HoloRowSound directData (97 : Fin 256) i := by
  apply holo_rows_of_natural directData 97 9 holo_dimension_code097
  intro j
  fin_cases j
  · exact holo_row_code097_index000
  · exact holo_row_code097_index001
  · exact holo_row_code097_index002
  · exact holo_row_code097_index003
  · exact holo_row_code097_index004
  · exact holo_row_code097_index005
  · exact holo_row_code097_index006
  · exact holo_row_code097_index007
  · exact holo_row_code097_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
