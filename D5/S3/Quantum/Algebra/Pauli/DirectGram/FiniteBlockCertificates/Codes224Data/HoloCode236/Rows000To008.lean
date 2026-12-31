/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode236/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code236 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode236/Rows000To008.holo_rows_code236
   digest: Exact holo_rows_code236 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code236Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code236_index000 :
    HoloNaturalRow directData (236 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 236 0 166 (sortPair 2 35) 1
  · change directData.holoMaps[236]!.pairNumbers[0]! = 166
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 166 (sortPair 2 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 35) 8 8 4 6 236
      masks002 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[0]! = 1
    rw [holo_signs_code236]
    decide
  · exact Or.inl rfl

theorem holo_row_code236_index001 :
    HoloNaturalRow directData (236 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 236 1 532 (sortPair 8 32) 1
  · change directData.holoMaps[236]!.pairNumbers[1]! = 532
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 532 (sortPair 8 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 32) 4 4 8 10 236
      masks008 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[1]! = 1
    rw [holo_signs_code236]
    decide
  · exact Or.inl rfl

theorem holo_row_code236_index002 :
    HoloNaturalRow directData (236 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 236 2 645 (sortPair 10 30) 1
  · change directData.holoMaps[236]!.pairNumbers[2]! = 645
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 645 (sortPair 10 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 30) 12 12 0 2 236
      masks010 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[2]! = 1
    rw [holo_signs_code236]
    decide
  · exact Or.inl rfl

theorem holo_row_code236_index003 :
    HoloNaturalRow directData (236 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 236 3 591 (sortPair 9 33) (-1)
  · change directData.holoMaps[236]!.pairNumbers[3]! = 591
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 591 (sortPair 9 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 33) 12 4 0 10 236
      masks009 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[3]! = (-1)
    rw [holo_signs_code236]
    decide
  · exact Or.inr rfl

theorem holo_row_code236_index004 :
    HoloNaturalRow directData (236 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 236 4 702 (sortPair 11 31) (-1)
  · change directData.holoMaps[236]!.pairNumbers[4]! = 702
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 702 (sortPair 11 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 31) 4 12 8 2 236
      masks011 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[4]! = (-1)
    rw [holo_signs_code236]
    decide
  · exact Or.inr rfl

theorem holo_row_code236_index005 :
    HoloNaturalRow directData (236 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 236 5 417 (sortPair 6 36) (-1)
  · change directData.holoMaps[236]!.pairNumbers[5]! = 417
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 417 (sortPair 6 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 36) 12 8 0 6 236
      masks006 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[5]! = (-1)
    rw [holo_signs_code236]
    decide
  · exact Or.inr rfl

theorem holo_row_code236_index006 :
    HoloNaturalRow directData (236 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 236 6 867 (sortPair 14 34) (-1)
  · change directData.holoMaps[236]!.pairNumbers[6]! = 867
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 867 (sortPair 14 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 34) 8 12 4 2 236
      masks014 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[6]! = (-1)
    rw [holo_signs_code236]
    decide
  · exact Or.inr rfl

theorem holo_row_code236_index007 :
    HoloNaturalRow directData (236 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 236 7 1201 (sortPair 21 25) (-1)
  · change directData.holoMaps[236]!.pairNumbers[7]! = 1201
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 1201 (sortPair 21 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 25) 6 4 10 10 236
      masks021 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[7]! = (-1)
    rw [holo_signs_code236]
    decide
  · exact Or.inr rfl

theorem holo_row_code236_index008 :
    HoloNaturalRow directData (236 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 236 8 1063 (sortPair 18 28) (-1)
  · change directData.holoMaps[236]!.pairNumbers[8]! = 1063
    rw [holo_numbers_code236]
    decide
  · exact row_decode_of_list_query directData 1063 (sortPair 18 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 28) 10 8 6 6 236
      masks018 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[236]!.signs[8]! = (-1)
    rw [holo_signs_code236]
    decide
  · exact Or.inr rfl

theorem holo_rows_code236 :
    ∀ i : Fin ((holoCoordinates directData).gram 236).dimension,
      HoloRowSound directData (236 : Fin 256) i := by
  apply holo_rows_of_natural directData 236 9 holo_dimension_code236
  intro j
  fin_cases j
  · exact holo_row_code236_index000
  · exact holo_row_code236_index001
  · exact holo_row_code236_index002
  · exact holo_row_code236_index003
  · exact holo_row_code236_index004
  · exact holo_row_code236_index005
  · exact holo_row_code236_index006
  · exact holo_row_code236_index007
  · exact holo_row_code236_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
