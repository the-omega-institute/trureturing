/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode177/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code177 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode177/Rows000To008.holo_rows_code177
   digest: Exact holo_rows_code177 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code177Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code177_index000 :
    HoloNaturalRow directData (177 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 177 0 251 (sortPair 3 56) 1
  · change directData.holoMaps[177]!.pairNumbers[0]! = 251
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 251 (sortPair 3 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 56) 0 8 1 3 177
      masks003 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[0]! = 1
    rw [holo_signs_code177]
    decide
  · exact Or.inl rfl

theorem holo_row_code177_index001 :
    HoloNaturalRow directData (177 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 177 1 1595 (sortPair 30 50) 1
  · change directData.holoMaps[177]!.pairNumbers[1]! = 1595
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1595 (sortPair 30 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 50) 0 2 1 9 177
      masks030 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[1]! = 1
    rw [holo_signs_code177]
    decide
  · exact Or.inl rfl

theorem holo_row_code177_index002 :
    HoloNaturalRow directData (177 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 177 2 1697 (sortPair 33 47) 1
  · change directData.holoMaps[177]!.pairNumbers[2]! = 1697
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1697 (sortPair 33 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 47) 0 10 1 1 177
      masks033 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[2]! = 1
    rw [holo_signs_code177]
    decide
  · exact Or.inl rfl

theorem holo_row_code177_index003 :
    HoloNaturalRow directData (177 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 177 3 1664 (sortPair 32 48) (-1)
  · change directData.holoMaps[177]!.pairNumbers[3]! = 1664
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1664 (sortPair 32 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 48) 8 10 9 1 177
      masks032 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[3]! = (-1)
    rw [holo_signs_code177]
    decide
  · exact Or.inr rfl

theorem holo_row_code177_index004 :
    HoloNaturalRow directData (177 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 177 4 1630 (sortPair 31 49) (-1)
  · change directData.holoMaps[177]!.pairNumbers[4]! = 1630
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1630 (sortPair 31 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 49) 8 2 9 9 177
      masks031 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[4]! = (-1)
    rw [holo_signs_code177]
    decide
  · exact Or.inr rfl

theorem holo_row_code177_index005 :
    HoloNaturalRow directData (177 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 177 5 1445 (sortPair 26 54) (-1)
  · change directData.holoMaps[177]!.pairNumbers[5]! = 1445
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1445 (sortPair 26 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 54) 2 10 3 1 177
      masks026 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[5]! = (-1)
    rw [holo_signs_code177]
    decide
  · exact Or.inr rfl

theorem holo_row_code177_index006 :
    HoloNaturalRow directData (177 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 177 6 1138 (sortPair 19 55) (-1)
  · change directData.holoMaps[177]!.pairNumbers[6]! = 1138
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1138 (sortPair 19 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 55) 2 8 3 3 177
      masks019 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[6]! = (-1)
    rw [holo_signs_code177]
    decide
  · exact Or.inr rfl

theorem holo_row_code177_index007 :
    HoloNaturalRow directData (177 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 177 7 1926 (sortPair 40 66) (-1)
  · change directData.holoMaps[177]!.pairNumbers[7]! = 1926
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 1926 (sortPair 40 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 66) 1 8 0 3 177
      masks040 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[7]! = (-1)
    rw [holo_signs_code177]
    decide
  · exact Or.inr rfl

theorem holo_row_code177_index008 :
    HoloNaturalRow directData (177 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 177 8 2061 (sortPair 46 60) (-1)
  · change directData.holoMaps[177]!.pairNumbers[8]! = 2061
    rw [holo_numbers_code177]
    decide
  · exact row_decode_of_list_query directData 2061 (sortPair 46 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 60) 1 2 0 9 177
      masks046 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[177]!.signs[8]! = (-1)
    rw [holo_signs_code177]
    decide
  · exact Or.inr rfl

theorem holo_rows_code177 :
    ∀ i : Fin ((holoCoordinates directData).gram 177).dimension,
      HoloRowSound directData (177 : Fin 256) i := by
  apply holo_rows_of_natural directData 177 9 holo_dimension_code177
  intro j
  fin_cases j
  · exact holo_row_code177_index000
  · exact holo_row_code177_index001
  · exact holo_row_code177_index002
  · exact holo_row_code177_index003
  · exact holo_row_code177_index004
  · exact holo_row_code177_index005
  · exact holo_row_code177_index006
  · exact holo_row_code177_index007
  · exact holo_row_code177_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
