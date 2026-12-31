/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode092/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code092 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode092/Rows000To008.holo_rows_code092
   digest: Exact holo_rows_code092 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code092Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code092_index000 :
    HoloNaturalRow directData (92 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 92 0 128 (sortPair 1 62) 1
  · change directData.holoMaps[92]!.pairNumbers[0]! = 128
    rw [holo_numbers_code092]
    decide
  · exact row_decode_of_list_query directData 128 (sortPair 1 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 62) 8 0 4 5 92
      masks001 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[92]!.signs[0]! = 1
    rw [holo_signs_code092]
    decide
  · exact Or.inl rfl

theorem holo_row_code092_index001 :
    HoloNaturalRow directData (92 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 92 1 558 (sortPair 8 58) 1
  · change directData.holoMaps[92]!.pairNumbers[1]! = 558
    rw [holo_numbers_code092]
    decide
  · exact row_decode_of_list_query directData 558 (sortPair 8 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 58) 4 4 8 1 92
      masks008 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[92]!.signs[1]! = 1
    rw [holo_signs_code092]
    decide
  · exact Or.inl rfl

theorem holo_row_code092_index002 :
    HoloNaturalRow directData (92 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 92 2 615 (sortPair 9 57) 1
  · change directData.holoMaps[92]!.pairNumbers[2]! = 615
    rw [holo_numbers_code092]
    decide
  · exact row_decode_of_list_query directData 615 (sortPair 9 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 57) 12 4 0 1 92
      masks009 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[92]!.signs[2]! = 1
    rw [holo_signs_code092]
    decide
  · exact Or.inl rfl

theorem holo_row_code092_index003 :
    HoloNaturalRow directData (92 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 92 3 675 (sortPair 10 60) 1
  · change directData.holoMaps[92]!.pairNumbers[3]! = 675
    rw [holo_numbers_code092]
    decide
  · exact row_decode_of_list_query directData 675 (sortPair 10 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 60) 12 12 0 9 92
      masks010 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[92]!.signs[3]! = 1
    rw [holo_signs_code092]
    decide
  · exact Or.inl rfl

theorem holo_row_code092_index004 :
    HoloNaturalRow directData (92 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 92 4 730 (sortPair 11 59) 1
  · change directData.holoMaps[92]!.pairNumbers[4]! = 730
    rw [holo_numbers_code092]
    decide
  · exact row_decode_of_list_query directData 730 (sortPair 11 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 59) 4 12 8 9 92
      masks011 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[92]!.signs[4]! = 1
    rw [holo_signs_code092]
    decide
  · exact Or.inl rfl

theorem holo_row_code092_index005 :
    HoloNaturalRow directData (92 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 92 5 383 (sortPair 5 63) (-1)
  · change directData.holoMaps[92]!.pairNumbers[5]! = 383
    rw [holo_numbers_code092]
    decide
  · exact row_decode_of_list_query directData 383 (sortPair 5 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 63) 12 0 0 5 92
      masks005 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[92]!.signs[5]! = (-1)
    rw [holo_signs_code092]
    decide
  · exact Or.inr rfl

theorem holo_row_code092_index006 :
    HoloNaturalRow directData (92 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 92 6 841 (sortPair 13 61) (-1)
  · change directData.holoMaps[92]!.pairNumbers[6]! = 841
    rw [holo_numbers_code092]
    decide
  · exact row_decode_of_list_query directData 841 (sortPair 13 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 61) 8 4 4 1 92
      masks013 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[92]!.signs[6]! = (-1)
    rw [holo_signs_code092]
    decide
  · exact Or.inr rfl

theorem holo_row_code092_index007 :
    HoloNaturalRow directData (92 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 92 7 1959 (sortPair 42 48) (-1)
  · change directData.holoMaps[92]!.pairNumbers[7]! = 1959
    rw [holo_numbers_code092]
    decide
  · exact row_decode_of_list_query directData 1959 (sortPair 42 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 48) 5 4 9 1 92
      masks042 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[92]!.signs[7]! = (-1)
    rw [holo_signs_code092]
    decide
  · exact Or.inr rfl

theorem holo_row_code092_index008 :
    HoloNaturalRow directData (92 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 92 8 1857 (sortPair 38 52) (-1)
  · change directData.holoMaps[92]!.pairNumbers[8]! = 1857
    rw [holo_numbers_code092]
    decide
  · exact row_decode_of_list_query directData 1857 (sortPair 38 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 52) 9 0 5 5 92
      masks038 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[92]!.signs[8]! = (-1)
    rw [holo_signs_code092]
    decide
  · exact Or.inr rfl

theorem holo_rows_code092 :
    ∀ i : Fin ((holoCoordinates directData).gram 92).dimension,
      HoloRowSound directData (92 : Fin 256) i := by
  apply holo_rows_of_natural directData 92 9 holo_dimension_code092
  intro j
  fin_cases j
  · exact holo_row_code092_index000
  · exact holo_row_code092_index001
  · exact holo_row_code092_index002
  · exact holo_row_code092_index003
  · exact holo_row_code092_index004
  · exact holo_row_code092_index005
  · exact holo_row_code092_index006
  · exact holo_row_code092_index007
  · exact holo_row_code092_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
