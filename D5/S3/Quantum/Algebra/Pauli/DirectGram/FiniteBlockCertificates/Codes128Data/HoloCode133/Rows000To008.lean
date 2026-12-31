/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode133/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code133 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode133/Rows000To008.holo_rows_code133
   digest: Exact holo_rows_code133 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code133Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code133_index000 :
    HoloNaturalRow directData (133 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 133 0 236 (sortPair 3 41) 1
  · change directData.holoMaps[133]!.pairNumbers[0]! = 236
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 236 (sortPair 3 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 41) 0 8 5 0 133
      masks003 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[0]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_row_code133_index001 :
    HoloNaturalRow directData (133 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 133 1 298 (sortPair 4 40) 1
  · change directData.holoMaps[133]!.pairNumbers[1]! = 298
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 298 (sortPair 4 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 40) 4 0 1 8 133
      masks004 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[1]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_row_code133_index002 :
    HoloNaturalRow directData (133 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 133 2 478 (sortPair 7 37) 1
  · change directData.holoMaps[133]!.pairNumbers[2]! = 478
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 478 (sortPair 7 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 37) 4 8 1 0 133
      masks007 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[2]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_row_code133_index003 :
    HoloNaturalRow directData (133 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 133 3 419 (sortPair 6 38) (-1)
  · change directData.holoMaps[133]!.pairNumbers[3]! = 419
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 419 (sortPair 6 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 38) 12 8 9 0 133
      masks006 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[3]! = (-1)
    rw [holo_signs_code133]
    decide
  · exact Or.inr rfl

theorem holo_row_code133_index004 :
    HoloNaturalRow directData (133 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 133 4 359 (sortPair 5 39) (-1)
  · change directData.holoMaps[133]!.pairNumbers[4]! = 359
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 359 (sortPair 5 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 39) 12 0 9 8 133
      masks005 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[4]! = (-1)
    rw [holo_signs_code133]
    decide
  · exact Or.inr rfl

theorem holo_row_code133_index005 :
    HoloNaturalRow directData (133 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 133 5 714 (sortPair 11 43) 1
  · change directData.holoMaps[133]!.pairNumbers[5]! = 714
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 714 (sortPair 11 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 43) 4 12 1 4 133
      masks011 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[5]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_row_code133_index006 :
    HoloNaturalRow directData (133 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 133 6 927 (sortPair 15 42) 1
  · change directData.holoMaps[133]!.pairNumbers[6]! = 927
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 927 (sortPair 15 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 42) 0 12 5 4 133
      masks015 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[6]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_row_code133_index007 :
    HoloNaturalRow directData (133 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 133 7 2136 (sortPair 50 61) 1
  · change directData.holoMaps[133]!.pairNumbers[7]! = 2136
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 2136 (sortPair 50 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 61) 1 9 4 1 133
      masks050 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[7]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_row_code133_index008 :
    HoloNaturalRow directData (133 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 133 8 2151 (sortPair 51 60) 1
  · change directData.holoMaps[133]!.pairNumbers[8]! = 2151
    rw [holo_numbers_code133]
    decide
  · exact row_decode_of_list_query directData 2151 (sortPair 51 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 60) 5 1 0 9 133
      masks051 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[133]!.signs[8]! = 1
    rw [holo_signs_code133]
    decide
  · exact Or.inl rfl

theorem holo_rows_code133 :
    ∀ i : Fin ((holoCoordinates directData).gram 133).dimension,
      HoloRowSound directData (133 : Fin 256) i := by
  apply holo_rows_of_natural directData 133 9 holo_dimension_code133
  intro j
  fin_cases j
  · exact holo_row_code133_index000
  · exact holo_row_code133_index001
  · exact holo_row_code133_index002
  · exact holo_row_code133_index003
  · exact holo_row_code133_index004
  · exact holo_row_code133_index005
  · exact holo_row_code133_index006
  · exact holo_row_code133_index007
  · exact holo_row_code133_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
