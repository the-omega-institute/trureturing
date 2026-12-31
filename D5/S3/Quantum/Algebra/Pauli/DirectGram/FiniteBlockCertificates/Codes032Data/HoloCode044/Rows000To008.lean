/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode044/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code044 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode044/Rows000To008.holo_rows_code044
   digest: Exact holo_rows_code044 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code044Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code044_index000 :
    HoloNaturalRow directData (44 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 44 0 100 (sortPair 1 34) 1
  · change directData.holoMaps[44]!.pairNumbers[0]! = 100
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 100 (sortPair 1 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 34) 8 0 4 2 44
      masks001 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[0]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index001 :
    HoloNaturalRow directData (44 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 44 1 289 (sortPair 4 31) 1
  · change directData.holoMaps[44]!.pairNumbers[1]! = 289
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 289 (sortPair 4 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 31) 4 0 8 2 44
      masks004 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[1]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index002 :
    HoloNaturalRow directData (44 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 44 2 350 (sortPair 5 30) 1
  · change directData.holoMaps[44]!.pairNumbers[2]! = 350
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 350 (sortPair 5 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 30) 12 0 0 2 44
      masks005 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[2]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index003 :
    HoloNaturalRow directData (44 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 44 3 414 (sortPair 6 33) 1
  · change directData.holoMaps[44]!.pairNumbers[3]! = 414
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 414 (sortPair 6 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 33) 12 8 0 10 44
      masks006 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[3]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index004 :
    HoloNaturalRow directData (44 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 44 4 473 (sortPair 7 32) 1
  · change directData.holoMaps[44]!.pairNumbers[4]! = 473
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 473 (sortPair 7 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 32) 4 8 8 10 44
      masks007 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[4]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index005 :
    HoloNaturalRow directData (44 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 44 5 594 (sortPair 9 36) 1
  · change directData.holoMaps[44]!.pairNumbers[5]! = 594
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 594 (sortPair 9 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 36) 12 4 0 6 44
      masks009 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[5]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index006 :
    HoloNaturalRow directData (44 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 44 6 815 (sortPair 13 35) 1
  · change directData.holoMaps[44]!.pairNumbers[6]! = 815
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 815 (sortPair 13 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 35) 8 4 4 6 44
      masks013 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[6]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index007 :
    HoloNaturalRow directData (44 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 44 7 1154 (sortPair 20 24) (-1)
  · change directData.holoMaps[44]!.pairNumbers[7]! = 1154
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 1154 (sortPair 20 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 24) 6 0 10 2 44
      masks020 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[7]! = (-1)
    rw [holo_signs_code044]
    decide
  · exact Or.inr rfl

theorem holo_row_code044_index008 :
    HoloNaturalRow directData (44 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 44 8 1013 (sortPair 17 27) (-1)
  · change directData.holoMaps[44]!.pairNumbers[8]! = 1013
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 1013 (sortPair 17 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 27) 10 0 6 2 44
      masks017 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[8]! = (-1)
    rw [holo_signs_code044]
    decide
  · exact Or.inr rfl

theorem holo_rows_code044 :
    ∀ i : Fin ((holoCoordinates directData).gram 44).dimension,
      HoloRowSound directData (44 : Fin 256) i := by
  apply holo_rows_of_natural directData 44 9 holo_dimension_code044
  intro j
  fin_cases j
  · exact holo_row_code044_index000
  · exact holo_row_code044_index001
  · exact holo_row_code044_index002
  · exact holo_row_code044_index003
  · exact holo_row_code044_index004
  · exact holo_row_code044_index005
  · exact holo_row_code044_index006
  · exact holo_row_code044_index007
  · exact holo_row_code044_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
