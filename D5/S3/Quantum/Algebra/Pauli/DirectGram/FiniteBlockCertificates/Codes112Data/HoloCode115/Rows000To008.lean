/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode115/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code115 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode115/Rows000To008.holo_rows_code115
   digest: Exact holo_rows_code115 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code115Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code115_index000 :
    HoloNaturalRow directData (115 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 115 0 781 (sortPair 12 55) 1
  · change directData.holoMaps[115]!.pairNumbers[0]! = 781
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 781 (sortPair 12 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 55) 0 4 3 3 115
      masks012 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[0]! = 1
    rw [holo_signs_code115]
    decide
  · exact Or.inl rfl

theorem holo_row_code115_index001 :
    HoloNaturalRow directData (115 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 115 1 1318 (sortPair 23 53) 1
  · change directData.holoMaps[115]!.pairNumbers[1]! = 1318
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 1318 (sortPair 23 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 53) 2 2 1 5 115
      masks023 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[1]! = 1
    rw [holo_signs_code115]
    decide
  · exact Or.inl rfl

theorem holo_row_code115_index002 :
    HoloNaturalRow directData (115 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 115 2 1555 (sortPair 29 47) 1
  · change directData.holoMaps[115]!.pairNumbers[2]! = 1555
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 1555 (sortPair 29 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 47) 2 6 1 1 115
      masks029 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[2]! = 1
    rw [holo_signs_code115]
    decide
  · exact Or.inl rfl

theorem holo_row_code115_index003 :
    HoloNaturalRow directData (115 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 115 3 1521 (sortPair 28 51) (-1)
  · change directData.holoMaps[115]!.pairNumbers[3]! = 1521
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 1521 (sortPair 28 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 51) 6 6 5 1 115
      masks028 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[3]! = (-1)
    rw [holo_signs_code115]
    decide
  · exact Or.inr rfl

theorem holo_row_code115_index004 :
    HoloNaturalRow directData (115 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 115 4 1483 (sortPair 27 52) (-1)
  · change directData.holoMaps[115]!.pairNumbers[4]! = 1483
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 1483 (sortPair 27 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 52) 6 2 5 5 115
      masks027 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[4]! = (-1)
    rw [holo_signs_code115]
    decide
  · exact Or.inr rfl

theorem holo_row_code115_index005 :
    HoloNaturalRow directData (115 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 115 5 1277 (sortPair 22 56) (-1)
  · change directData.holoMaps[115]!.pairNumbers[5]! = 1277
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 1277 (sortPair 22 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 56) 2 4 1 3 115
      masks022 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[5]! = (-1)
    rw [holo_signs_code115]
    decide
  · exact Or.inr rfl

theorem holo_row_code115_index006 :
    HoloNaturalRow directData (115 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 115 6 1800 (sortPair 36 54) (-1)
  · change directData.holoMaps[115]!.pairNumbers[6]! = 1800
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 1800 (sortPair 36 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 54) 0 6 3 1 115
      masks036 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[6]! = (-1)
    rw [holo_signs_code115]
    decide
  · exact Or.inr rfl

theorem holo_row_code115_index007 :
    HoloNaturalRow directData (115 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 115 7 2000 (sortPair 43 65) (-1)
  · change directData.holoMaps[115]!.pairNumbers[7]! = 2000
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 2000 (sortPair 43 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 65) 1 4 2 3 115
      masks043 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[7]! = (-1)
    rw [holo_signs_code115]
    decide
  · exact Or.inr rfl

theorem holo_row_code115_index008 :
    HoloNaturalRow directData (115 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 115 8 2043 (sortPair 45 63) (-1)
  · change directData.holoMaps[115]!.pairNumbers[8]! = 2043
    rw [holo_numbers_code115]
    decide
  · exact row_decode_of_list_query directData 2043 (sortPair 45 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 63) 3 2 0 5 115
      masks045 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[115]!.signs[8]! = (-1)
    rw [holo_signs_code115]
    decide
  · exact Or.inr rfl

theorem holo_rows_code115 :
    ∀ i : Fin ((holoCoordinates directData).gram 115).dimension,
      HoloRowSound directData (115 : Fin 256) i := by
  apply holo_rows_of_natural directData 115 9 holo_dimension_code115
  intro j
  fin_cases j
  · exact holo_row_code115_index000
  · exact holo_row_code115_index001
  · exact holo_row_code115_index002
  · exact holo_row_code115_index003
  · exact holo_row_code115_index004
  · exact holo_row_code115_index005
  · exact holo_row_code115_index006
  · exact holo_row_code115_index007
  · exact holo_row_code115_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
