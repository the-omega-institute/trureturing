/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode197/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code197 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode197/Rows000To008.holo_rows_code197
   digest: Exact holo_rows_code197 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code197Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code197_index000 :
    HoloNaturalRow directData (197 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 197 0 237 (sortPair 3 42) 1
  · change directData.holoMaps[197]!.pairNumbers[0]! = 237
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 237 (sortPair 3 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 42) 0 8 5 4 197
      masks003 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[0]! = 1
    rw [holo_signs_code197]
    decide
  · exact Or.inl rfl

theorem holo_row_code197_index001 :
    HoloNaturalRow directData (197 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 197 1 540 (sortPair 8 40) 1
  · change directData.holoMaps[197]!.pairNumbers[1]! = 540
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 540 (sortPair 8 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 40) 4 4 1 8 197
      masks008 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[1]! = 1
    rw [holo_signs_code197]
    decide
  · exact Or.inl rfl

theorem holo_row_code197_index002 :
    HoloNaturalRow directData (197 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 197 2 708 (sortPair 11 37) 1
  · change directData.holoMaps[197]!.pairNumbers[2]! = 708
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 708 (sortPair 11 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 37) 4 12 1 0 197
      masks011 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[2]! = 1
    rw [holo_signs_code197]
    decide
  · exact Or.inl rfl

theorem holo_row_code197_index003 :
    HoloNaturalRow directData (197 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 197 3 653 (sortPair 10 38) (-1)
  · change directData.holoMaps[197]!.pairNumbers[3]! = 653
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 653 (sortPair 10 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 38) 12 12 9 0 197
      masks010 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[3]! = (-1)
    rw [holo_signs_code197]
    decide
  · exact Or.inr rfl

theorem holo_row_code197_index004 :
    HoloNaturalRow directData (197 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 197 4 597 (sortPair 9 39) (-1)
  · change directData.holoMaps[197]!.pairNumbers[4]! = 597
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 597 (sortPair 9 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 39) 12 4 9 8 197
      masks009 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[4]! = (-1)
    rw [holo_signs_code197]
    decide
  · exact Or.inr rfl

theorem holo_row_code197_index005 :
    HoloNaturalRow directData (197 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 197 5 484 (sortPair 7 43) (-1)
  · change directData.holoMaps[197]!.pairNumbers[5]! = 484
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 484 (sortPair 7 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 43) 4 8 1 4 197
      masks007 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[5]! = (-1)
    rw [holo_signs_code197]
    decide
  · exact Or.inr rfl

theorem holo_row_code197_index006 :
    HoloNaturalRow directData (197 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 197 6 926 (sortPair 15 41) (-1)
  · change directData.holoMaps[197]!.pairNumbers[6]! = 926
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 926 (sortPair 15 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 41) 0 12 5 0 197
      masks015 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[6]! = (-1)
    rw [holo_signs_code197]
    decide
  · exact Or.inr rfl

theorem holo_row_code197_index007 :
    HoloNaturalRow directData (197 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 197 7 2137 (sortPair 50 62) 1
  · change directData.holoMaps[197]!.pairNumbers[7]! = 2137
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 2137 (sortPair 50 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 62) 1 9 4 5 197
      masks050 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[7]! = 1
    rw [holo_signs_code197]
    decide
  · exact Or.inl rfl

theorem holo_row_code197_index008 :
    HoloNaturalRow directData (197 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 197 8 2166 (sortPair 52 60) 1
  · change directData.holoMaps[197]!.pairNumbers[8]! = 2166
    rw [holo_numbers_code197]
    decide
  · exact row_decode_of_list_query directData 2166 (sortPair 52 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 60) 5 5 0 9 197
      masks052 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[197]!.signs[8]! = 1
    rw [holo_signs_code197]
    decide
  · exact Or.inl rfl

theorem holo_rows_code197 :
    ∀ i : Fin ((holoCoordinates directData).gram 197).dimension,
      HoloRowSound directData (197 : Fin 256) i := by
  apply holo_rows_of_natural directData 197 9 holo_dimension_code197
  intro j
  fin_cases j
  · exact holo_row_code197_index000
  · exact holo_row_code197_index001
  · exact holo_row_code197_index002
  · exact holo_row_code197_index003
  · exact holo_row_code197_index004
  · exact holo_row_code197_index005
  · exact holo_row_code197_index006
  · exact holo_row_code197_index007
  · exact holo_row_code197_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
