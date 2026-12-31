/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode230/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code230 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode230/Rows000To008.holo_rows_code230
   digest: Exact holo_rows_code230 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code230Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code230_index000 :
    HoloNaturalRow directData (230 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 230 0 223 (sortPair 3 28) 1
  · change directData.holoMaps[230]!.pairNumbers[0]! = 223
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 223 (sortPair 3 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 28) 0 8 6 6 230
      masks003 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[0]! = 1
    rw [holo_signs_code230]
    decide
  · exact Or.inl rfl

theorem holo_row_code230_index001 :
    HoloNaturalRow directData (230 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 230 1 526 (sortPair 8 26) 1
  · change directData.holoMaps[230]!.pairNumbers[1]! = 526
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 526 (sortPair 8 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 26) 4 4 2 10 230
      masks008 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[1]! = 1
    rw [holo_signs_code230]
    decide
  · exact Or.inl rfl

theorem holo_row_code230_index002 :
    HoloNaturalRow directData (230 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 230 2 694 (sortPair 11 23) 1
  · change directData.holoMaps[230]!.pairNumbers[2]! = 694
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 694 (sortPair 11 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 23) 4 12 2 2 230
      masks011 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[2]! = 1
    rw [holo_signs_code230]
    decide
  · exact Or.inl rfl

theorem holo_row_code230_index003 :
    HoloNaturalRow directData (230 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 230 3 639 (sortPair 10 24) (-1)
  · change directData.holoMaps[230]!.pairNumbers[3]! = 639
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 639 (sortPair 10 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 24) 12 12 10 2 230
      masks010 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[3]! = (-1)
    rw [holo_signs_code230]
    decide
  · exact Or.inr rfl

theorem holo_row_code230_index004 :
    HoloNaturalRow directData (230 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 230 4 583 (sortPair 9 25) (-1)
  · change directData.holoMaps[230]!.pairNumbers[4]! = 583
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 583 (sortPair 9 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 25) 12 4 10 10 230
      masks009 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[4]! = (-1)
    rw [holo_signs_code230]
    decide
  · exact Or.inr rfl

theorem holo_row_code230_index005 :
    HoloNaturalRow directData (230 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 230 5 470 (sortPair 7 29) (-1)
  · change directData.holoMaps[230]!.pairNumbers[5]! = 470
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 470 (sortPair 7 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 29) 4 8 2 6 230
      masks007 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[5]! = (-1)
    rw [holo_signs_code230]
    decide
  · exact Or.inr rfl

theorem holo_row_code230_index006 :
    HoloNaturalRow directData (230 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 230 6 912 (sortPair 15 27) (-1)
  · change directData.holoMaps[230]!.pairNumbers[6]! = 912
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 912 (sortPair 15 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 27) 0 12 6 2 230
      masks015 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[6]! = (-1)
    rw [holo_signs_code230]
    decide
  · exact Or.inr rfl

theorem holo_row_code230_index007 :
    HoloNaturalRow directData (230 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 230 7 1118 (sortPair 19 35) (-1)
  · change directData.holoMaps[230]!.pairNumbers[7]! = 1118
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 1118 (sortPair 19 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 35) 2 8 4 6 230
      masks019 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[7]! = (-1)
    rw [holo_signs_code230]
    decide
  · exact Or.inr rfl

theorem holo_row_code230_index008 :
    HoloNaturalRow directData (230 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 230 8 1209 (sortPair 21 33) (-1)
  · change directData.holoMaps[230]!.pairNumbers[8]! = 1209
    rw [holo_numbers_code230]
    decide
  · exact row_decode_of_list_query directData 1209 (sortPair 21 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 33) 6 4 0 10 230
      masks021 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[230]!.signs[8]! = (-1)
    rw [holo_signs_code230]
    decide
  · exact Or.inr rfl

theorem holo_rows_code230 :
    ∀ i : Fin ((holoCoordinates directData).gram 230).dimension,
      HoloRowSound directData (230 : Fin 256) i := by
  apply holo_rows_of_natural directData 230 9 holo_dimension_code230
  intro j
  fin_cases j
  · exact holo_row_code230_index000
  · exact holo_row_code230_index001
  · exact holo_row_code230_index002
  · exact holo_row_code230_index003
  · exact holo_row_code230_index004
  · exact holo_row_code230_index005
  · exact holo_row_code230_index006
  · exact holo_row_code230_index007
  · exact holo_row_code230_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
