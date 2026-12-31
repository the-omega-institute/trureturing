/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode166/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code166 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode166/Rows000To008.holo_rows_code166
   digest: Exact holo_rows_code166 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code166Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code166_index000 :
    HoloNaturalRow directData (166 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 166 0 222 (sortPair 3 27) 1
  · change directData.holoMaps[166]!.pairNumbers[0]! = 222
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 222 (sortPair 3 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 27) 0 8 6 2 166
      masks003 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[0]! = 1
    rw [holo_signs_code166]
    decide
  · exact Or.inl rfl

theorem holo_row_code166_index001 :
    HoloNaturalRow directData (166 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 166 1 284 (sortPair 4 26) 1
  · change directData.holoMaps[166]!.pairNumbers[1]! = 284
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 284 (sortPair 4 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 26) 4 0 2 10 166
      masks004 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[1]! = 1
    rw [holo_signs_code166]
    decide
  · exact Or.inl rfl

theorem holo_row_code166_index002 :
    HoloNaturalRow directData (166 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 166 2 464 (sortPair 7 23) 1
  · change directData.holoMaps[166]!.pairNumbers[2]! = 464
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 464 (sortPair 7 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 23) 4 8 2 2 166
      masks007 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[2]! = 1
    rw [holo_signs_code166]
    decide
  · exact Or.inl rfl

theorem holo_row_code166_index003 :
    HoloNaturalRow directData (166 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 166 3 405 (sortPair 6 24) (-1)
  · change directData.holoMaps[166]!.pairNumbers[3]! = 405
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 405 (sortPair 6 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 24) 12 8 10 2 166
      masks006 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[3]! = (-1)
    rw [holo_signs_code166]
    decide
  · exact Or.inr rfl

theorem holo_row_code166_index004 :
    HoloNaturalRow directData (166 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 166 4 345 (sortPair 5 25) (-1)
  · change directData.holoMaps[166]!.pairNumbers[4]! = 345
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 345 (sortPair 5 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 25) 12 0 10 10 166
      masks005 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[4]! = (-1)
    rw [holo_signs_code166]
    decide
  · exact Or.inr rfl

theorem holo_row_code166_index005 :
    HoloNaturalRow directData (166 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 166 5 700 (sortPair 11 29) 1
  · change directData.holoMaps[166]!.pairNumbers[5]! = 700
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 700 (sortPair 11 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 29) 4 12 2 6 166
      masks011 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[5]! = 1
    rw [holo_signs_code166]
    decide
  · exact Or.inl rfl

theorem holo_row_code166_index006 :
    HoloNaturalRow directData (166 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 166 6 913 (sortPair 15 28) 1
  · change directData.holoMaps[166]!.pairNumbers[6]! = 913
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 913 (sortPair 15 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 28) 0 12 6 6 166
      masks015 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[6]! = 1
    rw [holo_signs_code166]
    decide
  · exact Or.inl rfl

theorem holo_row_code166_index007 :
    HoloNaturalRow directData (166 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 166 7 1117 (sortPair 19 34) (-1)
  · change directData.holoMaps[166]!.pairNumbers[7]! = 1117
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 1117 (sortPair 19 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 34) 2 8 4 2 166
      masks019 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[7]! = (-1)
    rw [holo_signs_code166]
    decide
  · exact Or.inr rfl

theorem holo_row_code166_index008 :
    HoloNaturalRow directData (166 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 166 8 1163 (sortPair 20 33) (-1)
  · change directData.holoMaps[166]!.pairNumbers[8]! = 1163
    rw [holo_numbers_code166]
    decide
  · exact row_decode_of_list_query directData 1163 (sortPair 20 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 33) 6 0 0 10 166
      masks020 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[166]!.signs[8]! = (-1)
    rw [holo_signs_code166]
    decide
  · exact Or.inr rfl

theorem holo_rows_code166 :
    ∀ i : Fin ((holoCoordinates directData).gram 166).dimension,
      HoloRowSound directData (166 : Fin 256) i := by
  apply holo_rows_of_natural directData 166 9 holo_dimension_code166
  intro j
  fin_cases j
  · exact holo_row_code166_index000
  · exact holo_row_code166_index001
  · exact holo_row_code166_index002
  · exact holo_row_code166_index003
  · exact holo_row_code166_index004
  · exact holo_row_code166_index005
  · exact holo_row_code166_index006
  · exact holo_row_code166_index007
  · exact holo_row_code166_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
