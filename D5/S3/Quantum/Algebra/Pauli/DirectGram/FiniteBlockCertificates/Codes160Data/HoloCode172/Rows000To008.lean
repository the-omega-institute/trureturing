/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode172/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code172 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode172/Rows000To008.holo_rows_code172
   digest: Exact holo_rows_code172 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code172Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code172_index000 :
    HoloNaturalRow directData (172 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 172 0 165 (sortPair 2 34) 1
  · change directData.holoMaps[172]!.pairNumbers[0]! = 165
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 165 (sortPair 2 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 34) 8 8 4 2 172
      masks002 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[0]! = 1
    rw [holo_signs_code172]
    decide
  · exact Or.inl rfl

theorem holo_row_code172_index001 :
    HoloNaturalRow directData (172 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 172 1 290 (sortPair 4 32) 1
  · change directData.holoMaps[172]!.pairNumbers[1]! = 290
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 290 (sortPair 4 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 32) 4 0 8 10 172
      masks004 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[1]! = 1
    rw [holo_signs_code172]
    decide
  · exact Or.inl rfl

theorem holo_row_code172_index002 :
    HoloNaturalRow directData (172 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 172 2 411 (sortPair 6 30) 1
  · change directData.holoMaps[172]!.pairNumbers[2]! = 411
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 411 (sortPair 6 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 30) 12 8 0 2 172
      masks006 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[2]! = 1
    rw [holo_signs_code172]
    decide
  · exact Or.inl rfl

theorem holo_row_code172_index003 :
    HoloNaturalRow directData (172 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 172 3 353 (sortPair 5 33) (-1)
  · change directData.holoMaps[172]!.pairNumbers[3]! = 353
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 353 (sortPair 5 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 33) 12 0 0 10 172
      masks005 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[3]! = (-1)
    rw [holo_signs_code172]
    decide
  · exact Or.inr rfl

theorem holo_row_code172_index004 :
    HoloNaturalRow directData (172 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 172 4 472 (sortPair 7 31) (-1)
  · change directData.holoMaps[172]!.pairNumbers[4]! = 472
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 472 (sortPair 7 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 31) 4 8 8 2 172
      masks007 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[4]! = (-1)
    rw [holo_signs_code172]
    decide
  · exact Or.inr rfl

theorem holo_row_code172_index005 :
    HoloNaturalRow directData (172 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 172 5 651 (sortPair 10 36) 1
  · change directData.holoMaps[172]!.pairNumbers[5]! = 651
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 651 (sortPair 10 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 36) 12 12 0 6 172
      masks010 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[5]! = 1
    rw [holo_signs_code172]
    decide
  · exact Or.inl rfl

theorem holo_row_code172_index006 :
    HoloNaturalRow directData (172 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 172 6 868 (sortPair 14 35) 1
  · change directData.holoMaps[172]!.pairNumbers[6]! = 868
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 868 (sortPair 14 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 35) 8 12 4 6 172
      masks014 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[6]! = 1
    rw [holo_signs_code172]
    decide
  · exact Or.inl rfl

theorem holo_row_code172_index007 :
    HoloNaturalRow directData (172 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 172 7 1155 (sortPair 20 25) (-1)
  · change directData.holoMaps[172]!.pairNumbers[7]! = 1155
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 1155 (sortPair 20 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 25) 6 0 10 10 172
      masks020 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[7]! = (-1)
    rw [holo_signs_code172]
    decide
  · exact Or.inr rfl

theorem holo_row_code172_index008 :
    HoloNaturalRow directData (172 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 172 8 1062 (sortPair 18 27) (-1)
  · change directData.holoMaps[172]!.pairNumbers[8]! = 1062
    rw [holo_numbers_code172]
    decide
  · exact row_decode_of_list_query directData 1062 (sortPair 18 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 27) 10 8 6 2 172
      masks018 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[172]!.signs[8]! = (-1)
    rw [holo_signs_code172]
    decide
  · exact Or.inr rfl

theorem holo_rows_code172 :
    ∀ i : Fin ((holoCoordinates directData).gram 172).dimension,
      HoloRowSound directData (172 : Fin 256) i := by
  apply holo_rows_of_natural directData 172 9 holo_dimension_code172
  intro j
  fin_cases j
  · exact holo_row_code172_index000
  · exact holo_row_code172_index001
  · exact holo_row_code172_index002
  · exact holo_row_code172_index003
  · exact holo_row_code172_index004
  · exact holo_row_code172_index005
  · exact holo_row_code172_index006
  · exact holo_row_code172_index007
  · exact holo_row_code172_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
