/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode022/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code022 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode022/Rows000To008.holo_rows_code022
   digest: Exact holo_rows_code022 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code022Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code022_index000 :
    HoloNaturalRow directData (22 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 22 0 322 (sortPair 4 64) 1
  · change directData.holoMaps[22]!.pairNumbers[0]! = 322
    rw [holo_numbers_code022]
    decide
  · exact row_decode_of_list_query directData 322 (sortPair 4 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 64) 4 0 2 1 22
      masks004 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[22]!.signs[0]! = 1
    rw [holo_signs_code022]
    decide
  · exact Or.inl rfl

theorem holo_row_code022_index001 :
    HoloNaturalRow directData (22 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 22 1 997 (sortPair 16 61) 1
  · change directData.holoMaps[22]!.pairNumbers[1]! = 997
    rw [holo_numbers_code022]
    decide
  · exact row_decode_of_list_query directData 997 (sortPair 16 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 61) 2 0 4 1 22
      masks016 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[22]!.signs[1]! = 1
    rw [holo_signs_code022]
    decide
  · exact Or.inl rfl

theorem holo_row_code022_index002 :
    HoloNaturalRow directData (22 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 22 2 1187 (sortPair 20 57) 1
  · change directData.holoMaps[22]!.pairNumbers[2]! = 1187
    rw [holo_numbers_code022]
    decide
  · exact row_decode_of_list_query directData 1187 (sortPair 20 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 57) 6 0 0 1 22
      masks020 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[22]!.signs[2]! = 1
    rw [holo_signs_code022]
    decide
  · exact Or.inl rfl

theorem holo_row_code022_index003 :
    HoloNaturalRow directData (22 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 22 3 1239 (sortPair 21 63) 1
  · change directData.holoMaps[22]!.pairNumbers[3]! = 1239
    rw [holo_numbers_code022]
    decide
  · exact row_decode_of_list_query directData 1239 (sortPair 21 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 63) 6 4 0 5 22
      masks021 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[22]!.signs[3]! = 1
    rw [holo_signs_code022]
    decide
  · exact Or.inl rfl

theorem holo_row_code022_index004 :
    HoloNaturalRow directData (22 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 22 4 1283 (sortPair 22 62) 1
  · change directData.holoMaps[22]!.pairNumbers[4]! = 1283
    rw [holo_numbers_code022]
    decide
  · exact row_decode_of_list_query directData 1283 (sortPair 22 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 62) 2 4 4 5 22
      masks022 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[22]!.signs[4]! = 1
    rw [holo_signs_code022]
    decide
  · exact Or.inl rfl

theorem holo_row_code022_index005 :
    HoloNaturalRow directData (22 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 22 5 1497 (sortPair 27 66) 1
  · change directData.holoMaps[22]!.pairNumbers[5]! = 1497
    rw [holo_numbers_code022]
    decide
  · exact row_decode_of_list_query directData 1497 (sortPair 27 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 66) 6 2 0 3 22
      masks027 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[22]!.signs[5]! = 1
    rw [holo_signs_code022]
    decide
  · exact Or.inl rfl

theorem holo_row_code022_index006 :
    HoloNaturalRow directData (22 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 22 6 1748 (sortPair 34 65) 1
  · change directData.holoMaps[22]!.pairNumbers[6]! = 1748
    rw [holo_numbers_code022]
    decide
  · exact row_decode_of_list_query directData 1748 (sortPair 34 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 65) 4 2 2 3 22
      masks034 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[22]!.signs[6]! = 1
    rw [holo_signs_code022]
    decide
  · exact Or.inl rfl

theorem holo_row_code022_index007 :
    HoloNaturalRow directData (22 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 22 7 2009 (sortPair 44 51) (-1)
  · change directData.holoMaps[22]!.pairNumbers[7]! = 2009
    rw [holo_numbers_code022]
    decide
  · exact row_decode_of_list_query directData 2009 (sortPair 44 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 51) 3 0 5 1 22
      masks044 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[22]!.signs[7]! = (-1)
    rw [holo_signs_code022]
    decide
  · exact Or.inr rfl

theorem holo_row_code022_index008 :
    HoloNaturalRow directData (22 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 22 8 1940 (sortPair 41 54) (-1)
  · change directData.holoMaps[22]!.pairNumbers[8]! = 1940
    rw [holo_numbers_code022]
    decide
  · exact row_decode_of_list_query directData 1940 (sortPair 41 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 54) 5 0 3 1 22
      masks041 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[22]!.signs[8]! = (-1)
    rw [holo_signs_code022]
    decide
  · exact Or.inr rfl

theorem holo_rows_code022 :
    ∀ i : Fin ((holoCoordinates directData).gram 22).dimension,
      HoloRowSound directData (22 : Fin 256) i := by
  apply holo_rows_of_natural directData 22 9 holo_dimension_code022
  intro j
  fin_cases j
  · exact holo_row_code022_index000
  · exact holo_row_code022_index001
  · exact holo_row_code022_index002
  · exact holo_row_code022_index003
  · exact holo_row_code022_index004
  · exact holo_row_code022_index005
  · exact holo_row_code022_index006
  · exact holo_row_code022_index007
  · exact holo_row_code022_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
