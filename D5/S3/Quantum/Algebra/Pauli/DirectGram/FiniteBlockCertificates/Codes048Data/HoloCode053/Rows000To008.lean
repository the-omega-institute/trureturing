/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode053/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code053 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode053/Rows000To008.holo_rows_code053
   digest: Exact holo_rows_code053 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code053Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code053_index000 :
    HoloNaturalRow directData (53 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 53 0 314 (sortPair 4 56) 1
  · change directData.holoMaps[53]!.pairNumbers[0]! = 314
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 314 (sortPair 4 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 56) 4 0 1 3 53
      masks004 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[0]! = 1
    rw [holo_signs_code053]
    decide
  · exact Or.inl rfl

theorem holo_row_code053_index001 :
    HoloNaturalRow directData (53 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 53 1 1596 (sortPair 30 51) 1
  · change directData.holoMaps[53]!.pairNumbers[1]! = 1596
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1596 (sortPair 30 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 51) 0 2 5 1 53
      masks030 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[1]! = 1
    rw [holo_signs_code053]
    decide
  · exact Or.inl rfl

theorem holo_row_code053_index002 :
    HoloNaturalRow directData (53 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 53 2 1730 (sortPair 34 47) 1
  · change directData.holoMaps[53]!.pairNumbers[2]! = 1730
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1730 (sortPair 34 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 47) 4 2 1 1 53
      masks034 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[2]! = 1
    rw [holo_signs_code053]
    decide
  · exact Or.inl rfl

theorem holo_row_code053_index003 :
    HoloNaturalRow directData (53 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 53 3 1768 (sortPair 35 53) 1
  · change directData.holoMaps[53]!.pairNumbers[3]! = 1768
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1768 (sortPair 35 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 53) 4 6 1 5 53
      masks035 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[3]! = 1
    rw [holo_signs_code053]
    decide
  · exact Or.inl rfl

theorem holo_row_code053_index004 :
    HoloNaturalRow directData (53 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 53 4 1798 (sortPair 36 52) 1
  · change directData.holoMaps[53]!.pairNumbers[4]! = 1798
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1798 (sortPair 36 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 52) 0 6 5 5 53
      masks036 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[4]! = 1
    rw [holo_signs_code053]
    decide
  · exact Or.inl rfl

theorem holo_row_code053_index005 :
    HoloNaturalRow directData (53 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 53 5 1485 (sortPair 27 54) (-1)
  · change directData.holoMaps[53]!.pairNumbers[5]! = 1485
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1485 (sortPair 27 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 54) 6 2 3 1 53
      masks027 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[5]! = (-1)
    rw [holo_signs_code053]
    decide
  · exact Or.inr rfl

theorem holo_row_code053_index006 :
    HoloNaturalRow directData (53 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 53 6 1185 (sortPair 20 55) (-1)
  · change directData.holoMaps[53]!.pairNumbers[6]! = 1185
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1185 (sortPair 20 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 55) 6 0 3 3 53
      masks020 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[6]! = (-1)
    rw [holo_signs_code053]
    decide
  · exact Or.inr rfl

theorem holo_row_code053_index007 :
    HoloNaturalRow directData (53 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 53 7 1952 (sortPair 41 66) (-1)
  · change directData.holoMaps[53]!.pairNumbers[7]! = 1952
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 1952 (sortPair 41 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 66) 5 0 0 3 53
      masks041 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[7]! = (-1)
    rw [holo_signs_code053]
    decide
  · exact Or.inr rfl

theorem holo_row_code053_index008 :
    HoloNaturalRow directData (53 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 53 8 2062 (sortPair 46 61) (-1)
  · change directData.holoMaps[53]!.pairNumbers[8]! = 2062
    rw [holo_numbers_code053]
    decide
  · exact row_decode_of_list_query directData 2062 (sortPair 46 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 61) 1 2 4 1 53
      masks046 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[53]!.signs[8]! = (-1)
    rw [holo_signs_code053]
    decide
  · exact Or.inr rfl

theorem holo_rows_code053 :
    ∀ i : Fin ((holoCoordinates directData).gram 53).dimension,
      HoloRowSound directData (53 : Fin 256) i := by
  apply holo_rows_of_natural directData 53 9 holo_dimension_code053
  intro j
  fin_cases j
  · exact holo_row_code053_index000
  · exact holo_row_code053_index001
  · exact holo_row_code053_index002
  · exact holo_row_code053_index003
  · exact holo_row_code053_index004
  · exact holo_row_code053_index005
  · exact holo_row_code053_index006
  · exact holo_row_code053_index007
  · exact holo_row_code053_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
