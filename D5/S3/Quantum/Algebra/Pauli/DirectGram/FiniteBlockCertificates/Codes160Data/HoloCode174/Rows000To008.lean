/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode174/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code174 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode174/Rows000To008.holo_rows_code174
   digest: Exact holo_rows_code174 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code174Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code174_index000 :
    HoloNaturalRow directData (174 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 174 0 158 (sortPair 2 27) 1
  · change directData.holoMaps[174]!.pairNumbers[0]! = 158
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 158 (sortPair 2 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 27) 8 8 6 2 174
      masks002 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[0]! = 1
    rw [holo_signs_code174]
    decide
  · exact Or.inl rfl

theorem holo_row_code174_index001 :
    HoloNaturalRow directData (174 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 174 1 283 (sortPair 4 25) 1
  · change directData.holoMaps[174]!.pairNumbers[1]! = 283
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 283 (sortPair 4 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 25) 4 0 10 10 174
      masks004 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[1]! = 1
    rw [holo_signs_code174]
    decide
  · exact Or.inl rfl

theorem holo_row_code174_index002 :
    HoloNaturalRow directData (174 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 174 2 404 (sortPair 6 23) 1
  · change directData.holoMaps[174]!.pairNumbers[2]! = 404
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 404 (sortPair 6 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 23) 12 8 2 2 174
      masks006 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[2]! = 1
    rw [holo_signs_code174]
    decide
  · exact Or.inl rfl

theorem holo_row_code174_index003 :
    HoloNaturalRow directData (174 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 174 3 346 (sortPair 5 26) (-1)
  · change directData.holoMaps[174]!.pairNumbers[3]! = 346
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 346 (sortPair 5 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 26) 12 0 2 10 174
      masks005 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[3]! = (-1)
    rw [holo_signs_code174]
    decide
  · exact Or.inr rfl

theorem holo_row_code174_index004 :
    HoloNaturalRow directData (174 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 174 4 465 (sortPair 7 24) (-1)
  · change directData.holoMaps[174]!.pairNumbers[4]! = 465
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 465 (sortPair 7 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 24) 4 8 10 2 174
      masks007 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[4]! = (-1)
    rw [holo_signs_code174]
    decide
  · exact Or.inr rfl

theorem holo_row_code174_index005 :
    HoloNaturalRow directData (174 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 174 5 644 (sortPair 10 29) 1
  · change directData.holoMaps[174]!.pairNumbers[5]! = 644
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 644 (sortPair 10 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 29) 12 12 2 6 174
      masks010 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[5]! = 1
    rw [holo_signs_code174]
    decide
  · exact Or.inl rfl

theorem holo_row_code174_index006 :
    HoloNaturalRow directData (174 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 174 6 861 (sortPair 14 28) 1
  · change directData.holoMaps[174]!.pairNumbers[6]! = 861
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 861 (sortPair 14 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 28) 8 12 6 6 174
      masks014 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[6]! = 1
    rw [holo_signs_code174]
    decide
  · exact Or.inl rfl

theorem holo_row_code174_index007 :
    HoloNaturalRow directData (174 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 174 7 1069 (sortPair 18 34) (-1)
  · change directData.holoMaps[174]!.pairNumbers[7]! = 1069
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 1069 (sortPair 18 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 34) 10 8 4 2 174
      masks018 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[7]! = (-1)
    rw [holo_signs_code174]
    decide
  · exact Or.inr rfl

theorem holo_row_code174_index008 :
    HoloNaturalRow directData (174 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 174 8 1162 (sortPair 20 32) (-1)
  · change directData.holoMaps[174]!.pairNumbers[8]! = 1162
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 1162 (sortPair 20 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 32) 6 0 8 10 174
      masks020 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[8]! = (-1)
    rw [holo_signs_code174]
    decide
  · exact Or.inr rfl

theorem holo_rows_code174 :
    ∀ i : Fin ((holoCoordinates directData).gram 174).dimension,
      HoloRowSound directData (174 : Fin 256) i := by
  apply holo_rows_of_natural directData 174 9 holo_dimension_code174
  intro j
  fin_cases j
  · exact holo_row_code174_index000
  · exact holo_row_code174_index001
  · exact holo_row_code174_index002
  · exact holo_row_code174_index003
  · exact holo_row_code174_index004
  · exact holo_row_code174_index005
  · exact holo_row_code174_index006
  · exact holo_row_code174_index007
  · exact holo_row_code174_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
