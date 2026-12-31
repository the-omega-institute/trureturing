/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode139/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code139 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode139/Rows000To008.holo_rows_code139
   digest: Exact holo_rows_code139 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code139Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code139_index000 :
    HoloNaturalRow directData (139 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 139 0 175 (sortPair 2 44) 1
  · change directData.holoMaps[139]!.pairNumbers[0]! = 175
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 175 (sortPair 2 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 44) 8 8 3 0 139
      masks002 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[0]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_row_code139_index001 :
    HoloNaturalRow directData (139 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 139 1 975 (sortPair 16 39) 1
  · change directData.holoMaps[139]!.pairNumbers[1]! = 975
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 975 (sortPair 16 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 39) 2 0 9 8 139
      masks016 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[1]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_row_code139_index002 :
    HoloNaturalRow directData (139 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 139 2 1072 (sortPair 18 37) 1
  · change directData.holoMaps[139]!.pairNumbers[2]! = 1072
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 1072 (sortPair 18 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 37) 10 8 1 0 139
      masks018 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[2]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_row_code139_index003 :
    HoloNaturalRow directData (139 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 139 3 1026 (sortPair 17 40) (-1)
  · change directData.holoMaps[139]!.pairNumbers[3]! = 1026
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 1026 (sortPair 17 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 40) 10 0 1 8 139
      masks017 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[3]! = (-1)
    rw [holo_signs_code139]
    decide
  · exact Or.inr rfl

theorem holo_row_code139_index004 :
    HoloNaturalRow directData (139 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 139 4 1121 (sortPair 19 38) (-1)
  · change directData.holoMaps[139]!.pairNumbers[4]! = 1121
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 1121 (sortPair 19 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 38) 2 8 9 0 139
      masks019 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[4]! = (-1)
    rw [holo_signs_code139]
    decide
  · exact Or.inr rfl

theorem holo_row_code139_index005 :
    HoloNaturalRow directData (139 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 139 5 1396 (sortPair 25 46) 1
  · change directData.holoMaps[139]!.pairNumbers[5]! = 1396
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 1396 (sortPair 25 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 46) 10 10 1 2 139
      masks025 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[5]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_row_code139_index006 :
    HoloNaturalRow directData (139 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 139 6 1661 (sortPair 32 45) 1
  · change directData.holoMaps[139]!.pairNumbers[6]! = 1661
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 1661 (sortPair 32 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 45) 8 10 3 2 139
      masks032 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[6]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_row_code139_index007 :
    HoloNaturalRow directData (139 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 139 7 2122 (sortPair 49 64) 1
  · change directData.holoMaps[139]!.pairNumbers[7]! = 2122
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 2122 (sortPair 49 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 64) 9 9 2 1 139
      masks049 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[7]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_row_code139_index008 :
    HoloNaturalRow directData (139 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 139 8 2192 (sortPair 54 59) 1
  · change directData.holoMaps[139]!.pairNumbers[8]! = 2192
    rw [holo_numbers_code139]
    decide
  · exact row_decode_of_list_query directData 2192 (sortPair 54 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 59) 3 1 8 9 139
      masks054 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[139]!.signs[8]! = 1
    rw [holo_signs_code139]
    decide
  · exact Or.inl rfl

theorem holo_rows_code139 :
    ∀ i : Fin ((holoCoordinates directData).gram 139).dimension,
      HoloRowSound directData (139 : Fin 256) i := by
  apply holo_rows_of_natural directData 139 9 holo_dimension_code139
  intro j
  fin_cases j
  · exact holo_row_code139_index000
  · exact holo_row_code139_index001
  · exact holo_row_code139_index002
  · exact holo_row_code139_index003
  · exact holo_row_code139_index004
  · exact holo_row_code139_index005
  · exact holo_row_code139_index006
  · exact holo_row_code139_index007
  · exact holo_row_code139_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
