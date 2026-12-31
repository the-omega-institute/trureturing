/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode056/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code056 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode056/Rows000To008.holo_rows_code056
   digest: Exact holo_rows_code056 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code056Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code056_index000 :
    HoloNaturalRow directData (56 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 56 0 132 (sortPair 1 66) 1
  · change directData.holoMaps[56]!.pairNumbers[0]! = 132
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 132 (sortPair 1 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 66) 8 0 0 3 56
      masks001 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[0]! = 1
    rw [holo_signs_code056]
    decide
  · exact Or.inl rfl

theorem holo_row_code056_index001 :
    HoloNaturalRow directData (56 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 56 1 1603 (sortPair 30 58) 1
  · change directData.holoMaps[56]!.pairNumbers[1]! = 1603
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1603 (sortPair 30 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 58) 0 2 8 1 56
      masks030 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[1]! = 1
    rw [holo_signs_code056]
    decide
  · exact Or.inl rfl

theorem holo_row_code056_index002 :
    HoloNaturalRow directData (56 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 56 2 1638 (sortPair 31 57) 1
  · change directData.holoMaps[56]!.pairNumbers[2]! = 1638
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1638 (sortPair 31 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 57) 8 2 0 1 56
      masks031 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[2]! = 1
    rw [holo_signs_code056]
    decide
  · exact Or.inl rfl

theorem holo_row_code056_index003 :
    HoloNaturalRow directData (56 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 56 3 1676 (sortPair 32 60) 1
  · change directData.holoMaps[56]!.pairNumbers[3]! = 1676
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1676 (sortPair 32 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 60) 8 10 0 9 56
      masks032 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[3]! = 1
    rw [holo_signs_code056]
    decide
  · exact Or.inl rfl

theorem holo_row_code056_index004 :
    HoloNaturalRow directData (56 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 56 4 1709 (sortPair 33 59) 1
  · change directData.holoMaps[56]!.pairNumbers[4]! = 1709
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1709 (sortPair 33 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 59) 0 10 8 9 56
      masks033 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[4]! = 1
    rw [holo_signs_code056]
    decide
  · exact Or.inl rfl

theorem holo_row_code056_index005 :
    HoloNaturalRow directData (56 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 56 5 1372 (sortPair 24 64) (-1)
  · change directData.holoMaps[56]!.pairNumbers[5]! = 1372
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1372 (sortPair 24 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 64) 10 2 2 1 56
      masks024 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[5]! = (-1)
    rw [holo_signs_code056]
    decide
  · exact Or.inr rfl

theorem holo_row_code056_index006 :
    HoloNaturalRow directData (56 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 56 6 1051 (sortPair 17 65) (-1)
  · change directData.holoMaps[56]!.pairNumbers[6]! = 1051
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1051 (sortPair 17 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 65) 10 0 2 3 56
      masks017 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[6]! = (-1)
    rw [holo_signs_code056]
    decide
  · exact Or.inr rfl

theorem holo_row_code056_index007 :
    HoloNaturalRow directData (56 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 56 7 2049 (sortPair 46 48) (-1)
  · change directData.holoMaps[56]!.pairNumbers[7]! = 2049
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 2049 (sortPair 46 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 48) 1 2 9 1 56
      masks046 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[7]! = (-1)
    rw [holo_signs_code056]
    decide
  · exact Or.inr rfl

theorem holo_row_code056_index008 :
    HoloNaturalRow directData (56 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 56 8 1861 (sortPair 38 56) (-1)
  · change directData.holoMaps[56]!.pairNumbers[8]! = 1861
    rw [holo_numbers_code056]
    decide
  · exact row_decode_of_list_query directData 1861 (sortPair 38 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 56) 9 0 1 3 56
      masks038 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[56]!.signs[8]! = (-1)
    rw [holo_signs_code056]
    decide
  · exact Or.inr rfl

theorem holo_rows_code056 :
    ∀ i : Fin ((holoCoordinates directData).gram 56).dimension,
      HoloRowSound directData (56 : Fin 256) i := by
  apply holo_rows_of_natural directData 56 9 holo_dimension_code056
  intro j
  fin_cases j
  · exact holo_row_code056_index000
  · exact holo_row_code056_index001
  · exact holo_row_code056_index002
  · exact holo_row_code056_index003
  · exact holo_row_code056_index004
  · exact holo_row_code056_index005
  · exact holo_row_code056_index006
  · exact holo_row_code056_index007
  · exact holo_row_code056_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
