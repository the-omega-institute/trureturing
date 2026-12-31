/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode224/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code224 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode224/Rows000To008.holo_rows_code224
   digest: Exact holo_rows_code224 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code224Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code224_index000 :
    HoloNaturalRow directData (224 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 224 0 231 (sortPair 3 36) 1
  · change directData.holoMaps[224]!.pairNumbers[0]! = 231
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 231 (sortPair 3 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 36) 0 8 0 6 224
      masks003 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[0]! = 1
    rw [holo_signs_code224]
    decide
  · exact Or.inl rfl

theorem holo_row_code224_index001 :
    HoloNaturalRow directData (224 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 224 1 759 (sortPair 12 33) 1
  · change directData.holoMaps[224]!.pairNumbers[1]! = 759
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 759 (sortPair 12 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 33) 0 4 0 10 224
      masks012 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[1]! = 1
    rw [holo_signs_code224]
    decide
  · exact Or.inl rfl

theorem holo_row_code224_index002 :
    HoloNaturalRow directData (224 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 224 2 915 (sortPair 15 30) 1
  · change directData.holoMaps[224]!.pairNumbers[2]! = 915
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 915 (sortPair 15 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 30) 0 12 0 2 224
      masks015 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[2]! = 1
    rw [holo_signs_code224]
    decide
  · exact Or.inl rfl

theorem holo_row_code224_index003 :
    HoloNaturalRow directData (224 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 224 3 864 (sortPair 14 31) (-1)
  · change directData.holoMaps[224]!.pairNumbers[3]! = 864
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 864 (sortPair 14 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 31) 8 12 8 2 224
      masks014 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[3]! = (-1)
    rw [holo_signs_code224]
    decide
  · exact Or.inr rfl

theorem holo_row_code224_index004 :
    HoloNaturalRow directData (224 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 224 4 812 (sortPair 13 32) (-1)
  · change directData.holoMaps[224]!.pairNumbers[4]! = 812
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 812 (sortPair 13 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 32) 8 4 8 10 224
      masks013 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[4]! = (-1)
    rw [holo_signs_code224]
    decide
  · exact Or.inr rfl

theorem holo_row_code224_index005 :
    HoloNaturalRow directData (224 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 224 5 705 (sortPair 11 34) (-1)
  · change directData.holoMaps[224]!.pairNumbers[5]! = 705
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 705 (sortPair 11 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 34) 4 12 4 2 224
      masks011 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[5]! = (-1)
    rw [holo_signs_code224]
    decide
  · exact Or.inr rfl

theorem holo_row_code224_index006 :
    HoloNaturalRow directData (224 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 224 6 476 (sortPair 7 35) (-1)
  · change directData.holoMaps[224]!.pairNumbers[6]! = 476
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 476 (sortPair 7 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 35) 4 8 4 6 224
      masks007 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[6]! = (-1)
    rw [holo_signs_code224]
    decide
  · exact Or.inr rfl

theorem holo_row_code224_index007 :
    HoloNaturalRow directData (224 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 224 7 1247 (sortPair 22 26) (-1)
  · change directData.holoMaps[224]!.pairNumbers[7]! = 1247
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 1247 (sortPair 22 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 26) 2 4 2 10 224
      masks022 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[7]! = (-1)
    rw [holo_signs_code224]
    decide
  · exact Or.inr rfl

theorem holo_row_code224_index008 :
    HoloNaturalRow directData (224 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 224 8 1112 (sortPair 19 29) (-1)
  · change directData.holoMaps[224]!.pairNumbers[8]! = 1112
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 1112 (sortPair 19 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 29) 2 8 2 6 224
      masks019 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[8]! = (-1)
    rw [holo_signs_code224]
    decide
  · exact Or.inr rfl

theorem holo_rows_code224 :
    ∀ i : Fin ((holoCoordinates directData).gram 224).dimension,
      HoloRowSound directData (224 : Fin 256) i := by
  apply holo_rows_of_natural directData 224 9 holo_dimension_code224
  intro j
  fin_cases j
  · exact holo_row_code224_index000
  · exact holo_row_code224_index001
  · exact holo_row_code224_index002
  · exact holo_row_code224_index003
  · exact holo_row_code224_index004
  · exact holo_row_code224_index005
  · exact holo_row_code224_index006
  · exact holo_row_code224_index007
  · exact holo_row_code224_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
