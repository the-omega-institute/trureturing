/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode078/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code078 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode078/Rows000To008.holo_rows_code078
   digest: Exact holo_rows_code078 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code078Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code078_index000 :
    HoloNaturalRow directData (78 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 78 0 87 (sortPair 1 21) 1
  · change directData.holoMaps[78]!.pairNumbers[0]! = 87
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 87 (sortPair 1 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 21) 8 0 6 4 78
      masks001 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[0]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_row_code078_index001 :
    HoloNaturalRow directData (78 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 78 1 517 (sortPair 8 17) 1
  · change directData.holoMaps[78]!.pairNumbers[1]! = 517
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 517 (sortPair 8 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 17) 4 4 10 0 78
      masks008 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[1]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_row_code078_index002 :
    HoloNaturalRow directData (78 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 78 2 574 (sortPair 9 16) 1
  · change directData.holoMaps[78]!.pairNumbers[2]! = 574
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 574 (sortPair 9 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 16) 12 4 2 0 78
      masks009 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[2]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_row_code078_index003 :
    HoloNaturalRow directData (78 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 78 3 634 (sortPair 10 19) 1
  · change directData.holoMaps[78]!.pairNumbers[3]! = 634
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 634 (sortPair 10 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 19) 12 12 2 8 78
      masks010 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[3]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_row_code078_index004 :
    HoloNaturalRow directData (78 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 78 4 689 (sortPair 11 18) 1
  · change directData.holoMaps[78]!.pairNumbers[4]! = 689
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 689 (sortPair 11 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 18) 4 12 10 8 78
      masks011 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[4]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_row_code078_index005 :
    HoloNaturalRow directData (78 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 78 5 342 (sortPair 5 22) (-1)
  · change directData.holoMaps[78]!.pairNumbers[5]! = 342
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 342 (sortPair 5 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 22) 12 0 2 4 78
      masks005 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[5]! = (-1)
    rw [holo_signs_code078]
    decide
  · exact Or.inr rfl

theorem holo_row_code078_index006 :
    HoloNaturalRow directData (78 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 78 6 800 (sortPair 13 20) (-1)
  · change directData.holoMaps[78]!.pairNumbers[6]! = 800
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 800 (sortPair 13 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 20) 8 4 6 0 78
      masks013 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[6]! = (-1)
    rw [holo_signs_code078]
    decide
  · exact Or.inr rfl

theorem holo_row_code078_index007 :
    HoloNaturalRow directData (78 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 78 7 1343 (sortPair 24 35) 1
  · change directData.holoMaps[78]!.pairNumbers[7]! = 1343
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 1343 (sortPair 24 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 35) 10 2 4 6 78
      masks024 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[7]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_row_code078_index008 :
    HoloNaturalRow directData (78 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 78 8 1501 (sortPair 28 31) 1
  · change directData.holoMaps[78]!.pairNumbers[8]! = 1501
    rw [holo_numbers_code078]
    decide
  · exact row_decode_of_list_query directData 1501 (sortPair 28 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 31) 6 6 8 2 78
      masks028 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[78]!.signs[8]! = 1
    rw [holo_signs_code078]
    decide
  · exact Or.inl rfl

theorem holo_rows_code078 :
    ∀ i : Fin ((holoCoordinates directData).gram 78).dimension,
      HoloRowSound directData (78 : Fin 256) i := by
  apply holo_rows_of_natural directData 78 9 holo_dimension_code078
  intro j
  fin_cases j
  · exact holo_row_code078_index000
  · exact holo_row_code078_index001
  · exact holo_row_code078_index002
  · exact holo_row_code078_index003
  · exact holo_row_code078_index004
  · exact holo_row_code078_index005
  · exact holo_row_code078_index006
  · exact holo_row_code078_index007
  · exact holo_row_code078_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
