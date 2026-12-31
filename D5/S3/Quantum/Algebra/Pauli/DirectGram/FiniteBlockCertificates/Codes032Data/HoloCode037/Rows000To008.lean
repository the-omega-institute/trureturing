/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode037/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code037 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode037/Rows000To008.holo_rows_code037
   digest: Exact holo_rows_code037 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code037Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code037_index000 :
    HoloNaturalRow directData (37 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 37 0 304 (sortPair 4 46) 1
  · change directData.holoMaps[37]!.pairNumbers[0]! = 304
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 304 (sortPair 4 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 46) 4 0 1 2 37
      masks004 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[0]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_row_code037_index001 :
    HoloNaturalRow directData (37 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 37 1 1586 (sortPair 30 41) 1
  · change directData.holoMaps[37]!.pairNumbers[1]! = 1586
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 1586 (sortPair 30 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 41) 0 2 5 0 37
      masks030 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[1]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_row_code037_index002 :
    HoloNaturalRow directData (37 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 37 2 1720 (sortPair 34 37) 1
  · change directData.holoMaps[37]!.pairNumbers[2]! = 1720
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 1720 (sortPair 34 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 37) 4 2 1 0 37
      masks034 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[2]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_row_code037_index003 :
    HoloNaturalRow directData (37 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 37 3 1758 (sortPair 35 43) 1
  · change directData.holoMaps[37]!.pairNumbers[3]! = 1758
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 1758 (sortPair 35 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 43) 4 6 1 4 37
      masks035 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[3]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_row_code037_index004 :
    HoloNaturalRow directData (37 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 37 4 1788 (sortPair 36 42) 1
  · change directData.holoMaps[37]!.pairNumbers[4]! = 1788
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 1788 (sortPair 36 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 42) 0 6 5 4 37
      masks036 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[4]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_row_code037_index005 :
    HoloNaturalRow directData (37 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 37 5 1475 (sortPair 27 44) (-1)
  · change directData.holoMaps[37]!.pairNumbers[5]! = 1475
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 1475 (sortPair 27 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 44) 6 2 3 0 37
      masks027 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[5]! = (-1)
    rw [holo_signs_code037]
    decide
  · exact Or.inr rfl

theorem holo_row_code037_index006 :
    HoloNaturalRow directData (37 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 37 6 1175 (sortPair 20 45) (-1)
  · change directData.holoMaps[37]!.pairNumbers[6]! = 1175
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 1175 (sortPair 20 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 45) 6 0 3 2 37
      masks020 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[6]! = (-1)
    rw [holo_signs_code037]
    decide
  · exact Or.inr rfl

theorem holo_row_code037_index007 :
    HoloNaturalRow directData (37 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 37 7 2157 (sortPair 51 66) 1
  · change directData.holoMaps[37]!.pairNumbers[7]! = 2157
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 2157 (sortPair 51 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 66) 5 1 0 3 37
      masks051 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[7]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_row_code037_index008 :
    HoloNaturalRow directData (37 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 37 8 2217 (sortPair 56 61) 1
  · change directData.holoMaps[37]!.pairNumbers[8]! = 2217
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 2217 (sortPair 56 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 61) 1 3 4 1 37
      masks056 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[8]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_rows_code037 :
    ∀ i : Fin ((holoCoordinates directData).gram 37).dimension,
      HoloRowSound directData (37 : Fin 256) i := by
  apply holo_rows_of_natural directData 37 9 holo_dimension_code037
  intro j
  fin_cases j
  · exact holo_row_code037_index000
  · exact holo_row_code037_index001
  · exact holo_row_code037_index002
  · exact holo_row_code037_index003
  · exact holo_row_code037_index004
  · exact holo_row_code037_index005
  · exact holo_row_code037_index006
  · exact holo_row_code037_index007
  · exact holo_row_code037_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
