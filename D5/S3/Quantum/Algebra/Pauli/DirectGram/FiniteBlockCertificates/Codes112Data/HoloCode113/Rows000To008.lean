/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode113/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code113 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode113/Rows000To008.holo_rows_code113
   digest: Exact holo_rows_code113 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code113Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code113_index000 :
    HoloNaturalRow directData (113 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 113 0 782 (sortPair 12 56) 1
  · change directData.holoMaps[113]!.pairNumbers[0]! = 782
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 782 (sortPair 12 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 56) 0 4 1 3 113
      masks012 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[0]! = 1
    rw [holo_signs_code113]
    decide
  · exact Or.inl rfl

theorem holo_row_code113_index001 :
    HoloNaturalRow directData (113 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 113 1 1598 (sortPair 30 53) 1
  · change directData.holoMaps[113]!.pairNumbers[1]! = 1598
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 1598 (sortPair 30 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 53) 0 2 1 5 113
      masks030 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[1]! = 1
    rw [holo_signs_code113]
    decide
  · exact Or.inl rfl

theorem holo_row_code113_index002 :
    HoloNaturalRow directData (113 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 113 2 1793 (sortPair 36 47) 1
  · change directData.holoMaps[113]!.pairNumbers[2]! = 1793
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 1793 (sortPair 36 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 47) 0 6 1 1 113
      masks036 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[2]! = 1
    rw [holo_signs_code113]
    decide
  · exact Or.inl rfl

theorem holo_row_code113_index003 :
    HoloNaturalRow directData (113 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 113 3 1766 (sortPair 35 51) (-1)
  · change directData.holoMaps[113]!.pairNumbers[3]! = 1766
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 1766 (sortPair 35 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 51) 4 6 5 1 113
      masks035 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[3]! = (-1)
    rw [holo_signs_code113]
    decide
  · exact Or.inr rfl

theorem holo_row_code113_index004 :
    HoloNaturalRow directData (113 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 113 4 1735 (sortPair 34 52) (-1)
  · change directData.holoMaps[113]!.pairNumbers[4]! = 1735
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 1735 (sortPair 34 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 52) 4 2 5 5 113
      masks034 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[4]! = (-1)
    rw [holo_signs_code113]
    decide
  · exact Or.inr rfl

theorem holo_row_code113_index005 :
    HoloNaturalRow directData (113 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 113 5 1562 (sortPair 29 54) (-1)
  · change directData.holoMaps[113]!.pairNumbers[5]! = 1562
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 1562 (sortPair 29 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 54) 2 6 3 1 113
      masks029 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[5]! = (-1)
    rw [holo_signs_code113]
    decide
  · exact Or.inr rfl

theorem holo_row_code113_index006 :
    HoloNaturalRow directData (113 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 113 6 1276 (sortPair 22 55) (-1)
  · change directData.holoMaps[113]!.pairNumbers[6]! = 1276
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 1276 (sortPair 22 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 55) 2 4 3 3 113
      masks022 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[6]! = (-1)
    rw [holo_signs_code113]
    decide
  · exact Or.inr rfl

theorem holo_row_code113_index007 :
    HoloNaturalRow directData (113 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 113 7 2001 (sortPair 43 66) (-1)
  · change directData.holoMaps[113]!.pairNumbers[7]! = 2001
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 2001 (sortPair 43 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 66) 1 4 0 3 113
      masks043 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[7]! = (-1)
    rw [holo_signs_code113]
    decide
  · exact Or.inr rfl

theorem holo_row_code113_index008 :
    HoloNaturalRow directData (113 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 113 8 2064 (sortPair 46 63) (-1)
  · change directData.holoMaps[113]!.pairNumbers[8]! = 2064
    rw [holo_numbers_code113]
    decide
  · exact row_decode_of_list_query directData 2064 (sortPair 46 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 63) 1 2 0 5 113
      masks046 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[113]!.signs[8]! = (-1)
    rw [holo_signs_code113]
    decide
  · exact Or.inr rfl

theorem holo_rows_code113 :
    ∀ i : Fin ((holoCoordinates directData).gram 113).dimension,
      HoloRowSound directData (113 : Fin 256) i := by
  apply holo_rows_of_natural directData 113 9 holo_dimension_code113
  intro j
  fin_cases j
  · exact holo_row_code113_index000
  · exact holo_row_code113_index001
  · exact holo_row_code113_index002
  · exact holo_row_code113_index003
  · exact holo_row_code113_index004
  · exact holo_row_code113_index005
  · exact holo_row_code113_index006
  · exact holo_row_code113_index007
  · exact holo_row_code113_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
