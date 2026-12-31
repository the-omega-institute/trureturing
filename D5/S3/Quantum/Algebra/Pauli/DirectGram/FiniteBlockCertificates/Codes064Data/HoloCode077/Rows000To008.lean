/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode077/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code077 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode077/Rows000To008.holo_rows_code077
   digest: Exact holo_rows_code077 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code077Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code077_index000 :
    HoloNaturalRow directData (77 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 77 0 108 (sortPair 1 42) 1
  · change directData.holoMaps[77]!.pairNumbers[0]! = 108
    rw [holo_numbers_code077]
    decide
  · exact row_decode_of_list_query directData 108 (sortPair 1 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 42) 8 0 5 4 77
      masks001 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[77]!.signs[0]! = 1
    rw [holo_signs_code077]
    decide
  · exact Or.inl rfl

theorem holo_row_code077_index001 :
    HoloNaturalRow directData (77 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 77 1 538 (sortPair 8 38) 1
  · change directData.holoMaps[77]!.pairNumbers[1]! = 538
    rw [holo_numbers_code077]
    decide
  · exact row_decode_of_list_query directData 538 (sortPair 8 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 38) 4 4 9 0 77
      masks008 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[77]!.signs[1]! = 1
    rw [holo_signs_code077]
    decide
  · exact Or.inl rfl

theorem holo_row_code077_index002 :
    HoloNaturalRow directData (77 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 77 2 595 (sortPair 9 37) 1
  · change directData.holoMaps[77]!.pairNumbers[2]! = 595
    rw [holo_numbers_code077]
    decide
  · exact row_decode_of_list_query directData 595 (sortPair 9 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 37) 12 4 1 0 77
      masks009 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[77]!.signs[2]! = 1
    rw [holo_signs_code077]
    decide
  · exact Or.inl rfl

theorem holo_row_code077_index003 :
    HoloNaturalRow directData (77 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 77 3 655 (sortPair 10 40) 1
  · change directData.holoMaps[77]!.pairNumbers[3]! = 655
    rw [holo_numbers_code077]
    decide
  · exact row_decode_of_list_query directData 655 (sortPair 10 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 40) 12 12 1 8 77
      masks010 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[77]!.signs[3]! = 1
    rw [holo_signs_code077]
    decide
  · exact Or.inl rfl

theorem holo_row_code077_index004 :
    HoloNaturalRow directData (77 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 77 4 710 (sortPair 11 39) 1
  · change directData.holoMaps[77]!.pairNumbers[4]! = 710
    rw [holo_numbers_code077]
    decide
  · exact row_decode_of_list_query directData 710 (sortPair 11 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 39) 4 12 9 8 77
      masks011 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[77]!.signs[4]! = 1
    rw [holo_signs_code077]
    decide
  · exact Or.inl rfl

theorem holo_row_code077_index005 :
    HoloNaturalRow directData (77 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 77 5 363 (sortPair 5 43) (-1)
  · change directData.holoMaps[77]!.pairNumbers[5]! = 363
    rw [holo_numbers_code077]
    decide
  · exact row_decode_of_list_query directData 363 (sortPair 5 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 43) 12 0 1 4 77
      masks005 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[77]!.signs[5]! = (-1)
    rw [holo_signs_code077]
    decide
  · exact Or.inr rfl

theorem holo_row_code077_index006 :
    HoloNaturalRow directData (77 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 77 6 821 (sortPair 13 41) (-1)
  · change directData.holoMaps[77]!.pairNumbers[6]! = 821
    rw [holo_numbers_code077]
    decide
  · exact row_decode_of_list_query directData 821 (sortPair 13 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 41) 8 4 5 0 77
      masks013 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[77]!.signs[6]! = (-1)
    rw [holo_signs_code077]
    decide
  · exact Or.inr rfl

theorem holo_row_code077_index007 :
    HoloNaturalRow directData (77 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 77 7 2102 (sortPair 48 62) 1
  · change directData.holoMaps[77]!.pairNumbers[7]! = 2102
    rw [holo_numbers_code077]
    decide
  · exact row_decode_of_list_query directData 2102 (sortPair 48 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 62) 9 1 4 5 77
      masks048 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[77]!.signs[7]! = 1
    rw [holo_signs_code077]
    decide
  · exact Or.inl rfl

theorem holo_row_code077_index008 :
    HoloNaturalRow directData (77 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 77 8 2164 (sortPair 52 58) 1
  · change directData.holoMaps[77]!.pairNumbers[8]! = 2164
    rw [holo_numbers_code077]
    decide
  · exact row_decode_of_list_query directData 2164 (sortPair 52 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 58) 5 5 8 1 77
      masks052 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[77]!.signs[8]! = 1
    rw [holo_signs_code077]
    decide
  · exact Or.inl rfl

theorem holo_rows_code077 :
    ∀ i : Fin ((holoCoordinates directData).gram 77).dimension,
      HoloRowSound directData (77 : Fin 256) i := by
  apply holo_rows_of_natural directData 77 9 holo_dimension_code077
  intro j
  fin_cases j
  · exact holo_row_code077_index000
  · exact holo_row_code077_index001
  · exact holo_row_code077_index002
  · exact holo_row_code077_index003
  · exact holo_row_code077_index004
  · exact holo_row_code077_index005
  · exact holo_row_code077_index006
  · exact holo_row_code077_index007
  · exact holo_row_code077_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
