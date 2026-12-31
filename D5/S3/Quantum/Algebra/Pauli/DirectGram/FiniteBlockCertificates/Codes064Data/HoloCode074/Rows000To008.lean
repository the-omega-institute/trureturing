/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode074/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code074 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode074/Rows000To008.holo_rows_code074
   digest: Exact holo_rows_code074 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code074Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code074_index000 :
    HoloNaturalRow directData (74 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 74 0 88 (sortPair 1 22) 1
  · change directData.holoMaps[74]!.pairNumbers[0]! = 88
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 88 (sortPair 1 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 22) 8 0 2 4 74
      masks001 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[0]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_row_code074_index001 :
    HoloNaturalRow directData (74 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 74 1 743 (sortPair 12 17) 1
  · change directData.holoMaps[74]!.pairNumbers[1]! = 743
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 743 (sortPair 12 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 17) 0 4 10 0 74
      masks012 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[1]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_row_code074_index002 :
    HoloNaturalRow directData (74 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 74 2 796 (sortPair 13 16) 1
  · change directData.holoMaps[74]!.pairNumbers[2]! = 796
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 796 (sortPair 13 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 16) 8 4 2 0 74
      masks013 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[2]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_row_code074_index003 :
    HoloNaturalRow directData (74 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 74 3 852 (sortPair 14 19) 1
  · change directData.holoMaps[74]!.pairNumbers[3]! = 852
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 852 (sortPair 14 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 19) 8 12 2 8 74
      masks014 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[3]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_row_code074_index004 :
    HoloNaturalRow directData (74 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 74 4 903 (sortPair 15 18) 1
  · change directData.holoMaps[74]!.pairNumbers[4]! = 903
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 903 (sortPair 15 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 18) 0 12 10 8 74
      masks015 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[4]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_row_code074_index005 :
    HoloNaturalRow directData (74 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 74 5 578 (sortPair 9 20) (-1)
  · change directData.holoMaps[74]!.pairNumbers[5]! = 578
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 578 (sortPair 9 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 20) 12 4 6 0 74
      masks009 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[5]! = (-1)
    rw [holo_signs_code074]
    decide
  · exact Or.inr rfl

theorem holo_row_code074_index006 :
    HoloNaturalRow directData (74 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 74 6 341 (sortPair 5 21) (-1)
  · change directData.holoMaps[74]!.pairNumbers[6]! = 341
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 341 (sortPair 5 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 21) 12 0 6 4 74
      masks005 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[6]! = (-1)
    rw [holo_signs_code074]
    decide
  · exact Or.inr rfl

theorem holo_row_code074_index007 :
    HoloNaturalRow directData (74 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 74 7 1344 (sortPair 24 36) 1
  · change directData.holoMaps[74]!.pairNumbers[7]! = 1344
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 1344 (sortPair 24 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 36) 10 2 0 6 74
      masks024 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[7]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_row_code074_index008 :
    HoloNaturalRow directData (74 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 74 8 1539 (sortPair 29 31) 1
  · change directData.holoMaps[74]!.pairNumbers[8]! = 1539
    rw [holo_numbers_code074]
    decide
  · exact row_decode_of_list_query directData 1539 (sortPair 29 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 31) 2 6 8 2 74
      masks029 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[74]!.signs[8]! = 1
    rw [holo_signs_code074]
    decide
  · exact Or.inl rfl

theorem holo_rows_code074 :
    ∀ i : Fin ((holoCoordinates directData).gram 74).dimension,
      HoloRowSound directData (74 : Fin 256) i := by
  apply holo_rows_of_natural directData 74 9 holo_dimension_code074
  intro j
  fin_cases j
  · exact holo_row_code074_index000
  · exact holo_row_code074_index001
  · exact holo_row_code074_index002
  · exact holo_row_code074_index003
  · exact holo_row_code074_index004
  · exact holo_row_code074_index005
  · exact holo_row_code074_index006
  · exact holo_row_code074_index007
  · exact holo_row_code074_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
