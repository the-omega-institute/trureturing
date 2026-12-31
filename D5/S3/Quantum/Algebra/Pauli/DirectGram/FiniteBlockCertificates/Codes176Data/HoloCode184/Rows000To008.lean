/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode184/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code184 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode184/Rows000To008.holo_rows_code184
   digest: Exact holo_rows_code184 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code184Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code184_index000 :
    HoloNaturalRow directData (184 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 184 0 197 (sortPair 2 66) 1
  · change directData.holoMaps[184]!.pairNumbers[0]! = 197
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 197 (sortPair 2 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 66) 8 8 0 3 184
      masks002 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[0]! = 1
    rw [holo_signs_code184]
    decide
  · exact Or.inl rfl

theorem holo_row_code184_index001 :
    HoloNaturalRow directData (184 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 184 1 1604 (sortPair 30 59) 1
  · change directData.holoMaps[184]!.pairNumbers[1]! = 1604
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1604 (sortPair 30 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 59) 0 2 8 9 184
      masks030 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[1]! = 1
    rw [holo_signs_code184]
    decide
  · exact Or.inl rfl

theorem holo_row_code184_index002 :
    HoloNaturalRow directData (184 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 184 2 1673 (sortPair 32 57) 1
  · change directData.holoMaps[184]!.pairNumbers[2]! = 1673
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1673 (sortPair 32 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 57) 8 10 0 1 184
      masks032 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[2]! = 1
    rw [holo_signs_code184]
    decide
  · exact Or.inl rfl

theorem holo_row_code184_index003 :
    HoloNaturalRow directData (184 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 184 3 1641 (sortPair 31 60) (-1)
  · change directData.holoMaps[184]!.pairNumbers[3]! = 1641
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1641 (sortPair 31 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 60) 8 2 0 9 184
      masks031 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[3]! = (-1)
    rw [holo_signs_code184]
    decide
  · exact Or.inr rfl

theorem holo_row_code184_index004 :
    HoloNaturalRow directData (184 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 184 4 1708 (sortPair 33 58) (-1)
  · change directData.holoMaps[184]!.pairNumbers[4]! = 1708
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1708 (sortPair 33 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 58) 0 10 8 1 184
      masks033 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[4]! = (-1)
    rw [holo_signs_code184]
    decide
  · exact Or.inr rfl

theorem holo_row_code184_index005 :
    HoloNaturalRow directData (184 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 184 5 1414 (sortPair 25 64) (-1)
  · change directData.holoMaps[184]!.pairNumbers[5]! = 1414
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1414 (sortPair 25 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 64) 10 10 2 1 184
      masks025 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[5]! = (-1)
    rw [holo_signs_code184]
    decide
  · exact Or.inr rfl

theorem holo_row_code184_index006 :
    HoloNaturalRow directData (184 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 184 6 1100 (sortPair 18 65) (-1)
  · change directData.holoMaps[184]!.pairNumbers[6]! = 1100
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1100 (sortPair 18 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 65) 10 8 2 3 184
      masks018 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[6]! = (-1)
    rw [holo_signs_code184]
    decide
  · exact Or.inr rfl

theorem holo_row_code184_index007 :
    HoloNaturalRow directData (184 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 184 7 2050 (sortPair 46 49) (-1)
  · change directData.holoMaps[184]!.pairNumbers[7]! = 2050
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 2050 (sortPair 46 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 49) 1 2 9 9 184
      masks046 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[7]! = (-1)
    rw [holo_signs_code184]
    decide
  · exact Or.inr rfl

theorem holo_row_code184_index008 :
    HoloNaturalRow directData (184 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 184 8 1889 (sortPair 39 56) (-1)
  · change directData.holoMaps[184]!.pairNumbers[8]! = 1889
    rw [holo_numbers_code184]
    decide
  · exact row_decode_of_list_query directData 1889 (sortPair 39 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 56) 9 8 1 3 184
      masks039 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[184]!.signs[8]! = (-1)
    rw [holo_signs_code184]
    decide
  · exact Or.inr rfl

theorem holo_rows_code184 :
    ∀ i : Fin ((holoCoordinates directData).gram 184).dimension,
      HoloRowSound directData (184 : Fin 256) i := by
  apply holo_rows_of_natural directData 184 9 holo_dimension_code184
  intro j
  fin_cases j
  · exact holo_row_code184_index000
  · exact holo_row_code184_index001
  · exact holo_row_code184_index002
  · exact holo_row_code184_index003
  · exact holo_row_code184_index004
  · exact holo_row_code184_index005
  · exact holo_row_code184_index006
  · exact holo_row_code184_index007
  · exact holo_row_code184_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
