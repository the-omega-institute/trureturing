/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode138/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code138 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode138/Rows000To013.holo_rows_code138
   digest: Exact holo_rows_code138 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code138Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code138_index000 :
    HoloNaturalRow directData (138 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 138 0 18 (sortPair 0 18) 1
  · change directData.holoMaps[138]!.pairNumbers[0]! = 18
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 18 (sortPair 0 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 18) 0 0 10 8 138
      masks000 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[0]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index001 :
    HoloNaturalRow directData (138 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 138 1 147 (sortPair 2 16) 1
  · change directData.holoMaps[138]!.pairNumbers[1]! = 147
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 147 (sortPair 2 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 16) 8 8 2 0 138
      masks002 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[1]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index002 :
    HoloNaturalRow directData (138 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 138 2 401 (sortPair 6 20) 1
  · change directData.holoMaps[138]!.pairNumbers[2]! = 401
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 401 (sortPair 6 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 20) 12 8 6 0 138
      masks006 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[2]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index003 :
    HoloNaturalRow directData (138 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 138 3 636 (sortPair 10 21) 1
  · change directData.holoMaps[138]!.pairNumbers[3]! = 636
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 636 (sortPair 10 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 21) 12 12 6 4 138
      masks010 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[3]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index004 :
    HoloNaturalRow directData (138 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 138 4 855 (sortPair 14 22) 1
  · change directData.holoMaps[138]!.pairNumbers[4]! = 855
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 855 (sortPair 14 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 22) 8 12 2 4 138
      masks014 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[4]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index005 :
    HoloNaturalRow directData (138 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 138 5 1877 (sortPair 39 44) 1
  · change directData.holoMaps[138]!.pairNumbers[5]! = 1877
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 1877 (sortPair 39 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 44) 9 8 3 0 138
      masks039 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[5]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index006 :
    HoloNaturalRow directData (138 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 138 6 2112 (sortPair 49 54) 1
  · change directData.holoMaps[138]!.pairNumbers[6]! = 2112
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 2112 (sortPair 49 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 54) 9 9 3 1 138
      masks049 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[6]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index007 :
    HoloNaturalRow directData (138 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 138 7 2247 (sortPair 59 64) 1
  · change directData.holoMaps[138]!.pairNumbers[7]! = 2247
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 2247 (sortPair 59 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 59 64) 8 9 2 1 138
      masks059 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[7]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index008 :
    HoloNaturalRow directData (138 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 138 8 85 (sortPair 1 19) (-1)
  · change directData.holoMaps[138]!.pairNumbers[8]! = 85
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 85 (sortPair 1 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 19) 8 0 2 8 138
      masks001 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[8]! = (-1)
    rw [holo_signs_code138]
    decide
  · exact Or.inr rfl

theorem holo_row_code138_index009 :
    HoloNaturalRow directData (138 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 138 9 212 (sortPair 3 17) (-1)
  · change directData.holoMaps[138]!.pairNumbers[9]! = 212
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 212 (sortPair 3 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 17) 0 8 10 0 138
      masks003 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[9]! = (-1)
    rw [holo_signs_code138]
    decide
  · exact Or.inr rfl

theorem holo_row_code138_index010 :
    HoloNaturalRow directData (138 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 138 10 1297 (sortPair 23 32) 1
  · change directData.holoMaps[138]!.pairNumbers[10]! = 1297
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 1297 (sortPair 23 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 32) 2 2 8 10 138
      masks023 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[10]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index011 :
    HoloNaturalRow directData (138 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 138 11 1380 (sortPair 25 30) 1
  · change directData.holoMaps[138]!.pairNumbers[11]! = 1380
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 1380 (sortPair 25 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 30) 10 10 0 2 138
      masks025 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[11]! = 1
    rw [holo_signs_code138]
    decide
  · exact Or.inl rfl

theorem holo_row_code138_index012 :
    HoloNaturalRow directData (138 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 138 12 1341 (sortPair 24 33) (-1)
  · change directData.holoMaps[138]!.pairNumbers[12]! = 1341
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 1341 (sortPair 24 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 33) 10 2 0 10 138
      masks024 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[12]! = (-1)
    rw [holo_signs_code138]
    decide
  · exact Or.inr rfl

theorem holo_row_code138_index013 :
    HoloNaturalRow directData (138 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 138 13 1422 (sortPair 26 31) (-1)
  · change directData.holoMaps[138]!.pairNumbers[13]! = 1422
    rw [holo_numbers_code138]
    decide
  · exact row_decode_of_list_query directData 1422 (sortPair 26 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 31) 2 10 8 2 138
      masks026 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[138]!.signs[13]! = (-1)
    rw [holo_signs_code138]
    decide
  · exact Or.inr rfl

theorem holo_rows_code138 :
    ∀ i : Fin ((holoCoordinates directData).gram 138).dimension,
      HoloRowSound directData (138 : Fin 256) i := by
  apply holo_rows_of_natural directData 138 14 holo_dimension_code138
  intro j
  fin_cases j
  · exact holo_row_code138_index000
  · exact holo_row_code138_index001
  · exact holo_row_code138_index002
  · exact holo_row_code138_index003
  · exact holo_row_code138_index004
  · exact holo_row_code138_index005
  · exact holo_row_code138_index006
  · exact holo_row_code138_index007
  · exact holo_row_code138_index008
  · exact holo_row_code138_index009
  · exact holo_row_code138_index010
  · exact holo_row_code138_index011
  · exact holo_row_code138_index012
  · exact holo_row_code138_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
