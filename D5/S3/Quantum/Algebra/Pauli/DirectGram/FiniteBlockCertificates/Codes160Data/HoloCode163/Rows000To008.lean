/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode163/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code163 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode163/Rows000To008.holo_rows_code163
   digest: Exact holo_rows_code163 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code163Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code163_index000 :
    HoloNaturalRow directData (163 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 163 0 240 (sortPair 3 45) 1
  · change directData.holoMaps[163]!.pairNumbers[0]! = 240
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 240 (sortPair 3 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 45) 0 8 3 2 163
      masks003 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[0]! = 1
    rw [holo_signs_code163]
    decide
  · exact Or.inl rfl

theorem holo_row_code163_index001 :
    HoloNaturalRow directData (163 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 163 1 1305 (sortPair 23 40) 1
  · change directData.holoMaps[163]!.pairNumbers[1]! = 1305
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 1305 (sortPair 23 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 40) 2 2 1 8 163
      masks023 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[1]! = 1
    rw [holo_signs_code163]
    decide
  · exact Or.inl rfl

theorem holo_row_code163_index002 :
    HoloNaturalRow directData (163 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 163 2 1428 (sortPair 26 37) 1
  · change directData.holoMaps[163]!.pairNumbers[2]! = 1428
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 1428 (sortPair 26 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 37) 2 10 1 0 163
      masks026 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[2]! = 1
    rw [holo_signs_code163]
    decide
  · exact Or.inl rfl

theorem holo_row_code163_index003 :
    HoloNaturalRow directData (163 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 163 3 1388 (sortPair 25 38) (-1)
  · change directData.holoMaps[163]!.pairNumbers[3]! = 1388
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 1388 (sortPair 25 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 38) 10 10 9 0 163
      masks025 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[3]! = (-1)
    rw [holo_signs_code163]
    decide
  · exact Or.inr rfl

theorem holo_row_code163_index004 :
    HoloNaturalRow directData (163 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 163 4 1347 (sortPair 24 39) (-1)
  · change directData.holoMaps[163]!.pairNumbers[4]! = 1347
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 1347 (sortPair 24 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 39) 10 2 9 8 163
      masks024 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[4]! = (-1)
    rw [holo_signs_code163]
    decide
  · exact Or.inr rfl

theorem holo_row_code163_index005 :
    HoloNaturalRow directData (163 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 163 5 1129 (sortPair 19 46) (-1)
  · change directData.holoMaps[163]!.pairNumbers[5]! = 1129
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 1129 (sortPair 19 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 46) 2 8 1 2 163
      masks019 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[5]! = (-1)
    rw [holo_signs_code163]
    decide
  · exact Or.inr rfl

theorem holo_row_code163_index006 :
    HoloNaturalRow directData (163 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 163 6 1694 (sortPair 33 44) (-1)
  · change directData.holoMaps[163]!.pairNumbers[6]! = 1694
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 1694 (sortPair 33 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 44) 0 10 3 0 163
      masks033 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[6]! = (-1)
    rw [holo_signs_code163]
    decide
  · exact Or.inr rfl

theorem holo_row_code163_index007 :
    HoloNaturalRow directData (163 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 163 7 2140 (sortPair 50 65) 1
  · change directData.holoMaps[163]!.pairNumbers[7]! = 2140
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 2140 (sortPair 50 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 65) 1 9 2 3 163
      masks050 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[7]! = 1
    rw [holo_signs_code163]
    decide
  · exact Or.inl rfl

theorem holo_row_code163_index008 :
    HoloNaturalRow directData (163 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 163 8 2205 (sortPair 55 60) 1
  · change directData.holoMaps[163]!.pairNumbers[8]! = 2205
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 2205 (sortPair 55 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 60) 3 3 0 9 163
      masks055 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[8]! = 1
    rw [holo_signs_code163]
    decide
  · exact Or.inl rfl

theorem holo_rows_code163 :
    ∀ i : Fin ((holoCoordinates directData).gram 163).dimension,
      HoloRowSound directData (163 : Fin 256) i := by
  apply holo_rows_of_natural directData 163 9 holo_dimension_code163
  intro j
  fin_cases j
  · exact holo_row_code163_index000
  · exact holo_row_code163_index001
  · exact holo_row_code163_index002
  · exact holo_row_code163_index003
  · exact holo_row_code163_index004
  · exact holo_row_code163_index005
  · exact holo_row_code163_index006
  · exact holo_row_code163_index007
  · exact holo_row_code163_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
