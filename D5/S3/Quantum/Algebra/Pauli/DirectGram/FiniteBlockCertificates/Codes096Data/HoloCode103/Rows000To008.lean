/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode103/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code103 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode103/Rows000To008.holo_rows_code103
   digest: Exact holo_rows_code103 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code103Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code103_index000 :
    HoloNaturalRow directData (103 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 103 0 545 (sortPair 8 45) 1
  · change directData.holoMaps[103]!.pairNumbers[0]! = 545
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 545 (sortPair 8 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 45) 4 4 3 2 103
      masks008 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[0]! = 1
    rw [holo_signs_code103]
    decide
  · exact Or.inl rfl

theorem holo_row_code103_index001 :
    HoloNaturalRow directData (103 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 103 1 1307 (sortPair 23 42) 1
  · change directData.holoMaps[103]!.pairNumbers[1]! = 1307
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 1307 (sortPair 23 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 42) 2 2 5 4 103
      masks023 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[1]! = 1
    rw [holo_signs_code103]
    decide
  · exact Or.inl rfl

theorem holo_row_code103_index002 :
    HoloNaturalRow directData (103 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 103 2 1507 (sortPair 28 37) 1
  · change directData.holoMaps[103]!.pairNumbers[2]! = 1507
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 1507 (sortPair 28 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 37) 6 6 1 0 103
      masks028 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[2]! = 1
    rw [holo_signs_code103]
    decide
  · exact Or.inl rfl

theorem holo_row_code103_index003 :
    HoloNaturalRow directData (103 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 103 3 1474 (sortPair 27 43) (-1)
  · change directData.holoMaps[103]!.pairNumbers[3]! = 1474
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 1474 (sortPair 27 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 43) 6 2 1 4 103
      masks027 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[3]! = (-1)
    rw [holo_signs_code103]
    decide
  · exact Or.inr rfl

theorem holo_row_code103_index004 :
    HoloNaturalRow directData (103 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 103 4 1549 (sortPair 29 41) (-1)
  · change directData.holoMaps[103]!.pairNumbers[4]! = 1549
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 1549 (sortPair 29 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 41) 2 6 5 0 103
      masks029 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[4]! = (-1)
    rw [holo_signs_code103]
    decide
  · exact Or.inr rfl

theorem holo_row_code103_index005 :
    HoloNaturalRow directData (103 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 103 5 1222 (sortPair 21 46) (-1)
  · change directData.holoMaps[103]!.pairNumbers[5]! = 1222
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 1222 (sortPair 21 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 46) 6 4 1 2 103
      masks021 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[5]! = (-1)
    rw [holo_signs_code103]
    decide
  · exact Or.inr rfl

theorem holo_row_code103_index006 :
    HoloNaturalRow directData (103 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 103 6 1759 (sortPair 35 44) (-1)
  · change directData.holoMaps[103]!.pairNumbers[6]! = 1759
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 1759 (sortPair 35 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 44) 4 6 3 0 103
      masks035 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[6]! = (-1)
    rw [holo_signs_code103]
    decide
  · exact Or.inr rfl

theorem holo_row_code103_index007 :
    HoloNaturalRow directData (103 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 103 7 2171 (sortPair 52 65) 1
  · change directData.holoMaps[103]!.pairNumbers[7]! = 2171
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 2171 (sortPair 52 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 65) 5 5 2 3 103
      masks052 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[7]! = 1
    rw [holo_signs_code103]
    decide
  · exact Or.inl rfl

theorem holo_row_code103_index008 :
    HoloNaturalRow directData (103 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 103 8 2207 (sortPair 55 62) 1
  · change directData.holoMaps[103]!.pairNumbers[8]! = 2207
    rw [holo_numbers_code103]
    decide
  · exact row_decode_of_list_query directData 2207 (sortPair 55 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 62) 3 3 4 5 103
      masks055 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[103]!.signs[8]! = 1
    rw [holo_signs_code103]
    decide
  · exact Or.inl rfl

theorem holo_rows_code103 :
    ∀ i : Fin ((holoCoordinates directData).gram 103).dimension,
      HoloRowSound directData (103 : Fin 256) i := by
  apply holo_rows_of_natural directData 103 9 holo_dimension_code103
  intro j
  fin_cases j
  · exact holo_row_code103_index000
  · exact holo_row_code103_index001
  · exact holo_row_code103_index002
  · exact holo_row_code103_index003
  · exact holo_row_code103_index004
  · exact holo_row_code103_index005
  · exact holo_row_code103_index006
  · exact holo_row_code103_index007
  · exact holo_row_code103_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
