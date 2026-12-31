/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode234/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code234 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode234/Rows000To008.holo_rows_code234
   digest: Exact holo_rows_code234 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code234Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code234_index000 :
    HoloNaturalRow directData (234 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 234 0 160 (sortPair 2 29) 1
  · change directData.holoMaps[234]!.pairNumbers[0]! = 160
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 160 (sortPair 2 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 29) 8 8 2 6 234
      masks002 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[0]! = 1
    rw [holo_signs_code234]
    decide
  · exact Or.inl rfl

theorem holo_row_code234_index001 :
    HoloNaturalRow directData (234 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 234 1 751 (sortPair 12 25) 1
  · change directData.holoMaps[234]!.pairNumbers[1]! = 751
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 751 (sortPair 12 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 25) 0 4 10 10 234
      masks012 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[1]! = 1
    rw [holo_signs_code234]
    decide
  · exact Or.inl rfl

theorem holo_row_code234_index002 :
    HoloNaturalRow directData (234 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 234 2 856 (sortPair 14 23) 1
  · change directData.holoMaps[234]!.pairNumbers[2]! = 856
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 856 (sortPair 14 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 23) 8 12 2 2 234
      masks014 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[2]! = 1
    rw [holo_signs_code234]
    decide
  · exact Or.inl rfl

theorem holo_row_code234_index003 :
    HoloNaturalRow directData (234 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 234 3 806 (sortPair 13 26) (-1)
  · change directData.holoMaps[234]!.pairNumbers[3]! = 806
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 806 (sortPair 13 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 26) 8 4 2 10 234
      masks013 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[3]! = (-1)
    rw [holo_signs_code234]
    decide
  · exact Or.inr rfl

theorem holo_row_code234_index004 :
    HoloNaturalRow directData (234 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 234 4 909 (sortPair 15 24) (-1)
  · change directData.holoMaps[234]!.pairNumbers[4]! = 909
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 909 (sortPair 15 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 24) 0 12 10 2 234
      masks015 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[4]! = (-1)
    rw [holo_signs_code234]
    decide
  · exact Or.inr rfl

theorem holo_row_code234_index005 :
    HoloNaturalRow directData (234 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 234 5 642 (sortPair 10 27) (-1)
  · change directData.holoMaps[234]!.pairNumbers[5]! = 642
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 642 (sortPair 10 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 27) 12 12 6 2 234
      masks010 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[5]! = (-1)
    rw [holo_signs_code234]
    decide
  · exact Or.inr rfl

theorem holo_row_code234_index006 :
    HoloNaturalRow directData (234 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 234 6 409 (sortPair 6 28) (-1)
  · change directData.holoMaps[234]!.pairNumbers[6]! = 409
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 409 (sortPair 6 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 28) 12 8 6 6 234
      masks006 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[6]! = (-1)
    rw [holo_signs_code234]
    decide
  · exact Or.inr rfl

theorem holo_row_code234_index007 :
    HoloNaturalRow directData (234 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 234 7 1071 (sortPair 18 36) (-1)
  · change directData.holoMaps[234]!.pairNumbers[7]! = 1071
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 1071 (sortPair 18 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 36) 10 8 0 6 234
      masks018 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[7]! = (-1)
    rw [holo_signs_code234]
    decide
  · exact Or.inr rfl

theorem holo_row_code234_index008 :
    HoloNaturalRow directData (234 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 234 8 1253 (sortPair 22 32) (-1)
  · change directData.holoMaps[234]!.pairNumbers[8]! = 1253
    rw [holo_numbers_code234]
    decide
  · exact row_decode_of_list_query directData 1253 (sortPair 22 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 32) 2 4 8 10 234
      masks022 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[234]!.signs[8]! = (-1)
    rw [holo_signs_code234]
    decide
  · exact Or.inr rfl

theorem holo_rows_code234 :
    ∀ i : Fin ((holoCoordinates directData).gram 234).dimension,
      HoloRowSound directData (234 : Fin 256) i := by
  apply holo_rows_of_natural directData 234 9 holo_dimension_code234
  intro j
  fin_cases j
  · exact holo_row_code234_index000
  · exact holo_row_code234_index001
  · exact holo_row_code234_index002
  · exact holo_row_code234_index003
  · exact holo_row_code234_index004
  · exact holo_row_code234_index005
  · exact holo_row_code234_index006
  · exact holo_row_code234_index007
  · exact holo_row_code234_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
