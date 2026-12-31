/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode112/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code112 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode112/Rows000To008.holo_rows_code112
   digest: Exact holo_rows_code112 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code112Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code112_index000 :
    HoloNaturalRow directData (112 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 112 0 792 (sortPair 12 66) 1
  · change directData.holoMaps[112]!.pairNumbers[0]! = 792
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 792 (sortPair 12 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 66) 0 4 0 3 112
      masks012 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[0]! = 1
    rw [holo_signs_code112]
    decide
  · exact Or.inl rfl

theorem holo_row_code112_index001 :
    HoloNaturalRow directData (112 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 112 1 1608 (sortPair 30 63) 1
  · change directData.holoMaps[112]!.pairNumbers[1]! = 1608
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1608 (sortPair 30 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 63) 0 2 0 5 112
      masks030 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[1]! = 1
    rw [holo_signs_code112]
    decide
  · exact Or.inl rfl

theorem holo_row_code112_index002 :
    HoloNaturalRow directData (112 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 112 2 1803 (sortPair 36 57) 1
  · change directData.holoMaps[112]!.pairNumbers[2]! = 1803
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1803 (sortPair 36 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 57) 0 6 0 1 112
      masks036 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[2]! = 1
    rw [holo_signs_code112]
    decide
  · exact Or.inl rfl

theorem holo_row_code112_index003 :
    HoloNaturalRow directData (112 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 112 3 1776 (sortPair 35 61) (-1)
  · change directData.holoMaps[112]!.pairNumbers[3]! = 1776
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1776 (sortPair 35 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 61) 4 6 4 1 112
      masks035 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[3]! = (-1)
    rw [holo_signs_code112]
    decide
  · exact Or.inr rfl

theorem holo_row_code112_index004 :
    HoloNaturalRow directData (112 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 112 4 1745 (sortPair 34 62) (-1)
  · change directData.holoMaps[112]!.pairNumbers[4]! = 1745
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1745 (sortPair 34 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 62) 4 2 4 5 112
      masks034 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[4]! = (-1)
    rw [holo_signs_code112]
    decide
  · exact Or.inr rfl

theorem holo_row_code112_index005 :
    HoloNaturalRow directData (112 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 112 5 1572 (sortPair 29 64) (-1)
  · change directData.holoMaps[112]!.pairNumbers[5]! = 1572
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1572 (sortPair 29 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 64) 2 6 2 1 112
      masks029 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[5]! = (-1)
    rw [holo_signs_code112]
    decide
  · exact Or.inr rfl

theorem holo_row_code112_index006 :
    HoloNaturalRow directData (112 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 112 6 1286 (sortPair 22 65) (-1)
  · change directData.holoMaps[112]!.pairNumbers[6]! = 1286
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1286 (sortPair 22 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 65) 2 4 2 3 112
      masks022 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[6]! = (-1)
    rw [holo_signs_code112]
    decide
  · exact Or.inr rfl

theorem holo_row_code112_index007 :
    HoloNaturalRow directData (112 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 112 7 2054 (sortPair 46 53) (-1)
  · change directData.holoMaps[112]!.pairNumbers[7]! = 2054
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 2054 (sortPair 46 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 53) 1 2 1 5 112
      masks046 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[7]! = (-1)
    rw [holo_signs_code112]
    decide
  · exact Or.inr rfl

theorem holo_row_code112_index008 :
    HoloNaturalRow directData (112 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 112 8 1991 (sortPair 43 56) (-1)
  · change directData.holoMaps[112]!.pairNumbers[8]! = 1991
    rw [holo_numbers_code112]
    decide
  · exact row_decode_of_list_query directData 1991 (sortPair 43 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 56) 1 4 1 3 112
      masks043 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[112]!.signs[8]! = (-1)
    rw [holo_signs_code112]
    decide
  · exact Or.inr rfl

theorem holo_rows_code112 :
    ∀ i : Fin ((holoCoordinates directData).gram 112).dimension,
      HoloRowSound directData (112 : Fin 256) i := by
  apply holo_rows_of_natural directData 112 9 holo_dimension_code112
  intro j
  fin_cases j
  · exact holo_row_code112_index000
  · exact holo_row_code112_index001
  · exact holo_row_code112_index002
  · exact holo_row_code112_index003
  · exact holo_row_code112_index004
  · exact holo_row_code112_index005
  · exact holo_row_code112_index006
  · exact holo_row_code112_index007
  · exact holo_row_code112_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
