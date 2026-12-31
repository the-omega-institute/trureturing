/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode057/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code057 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode057/Rows000To008.holo_rows_code057
   digest: Exact holo_rows_code057 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code057Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code057_index000 :
    HoloNaturalRow directData (57 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 57 0 122 (sortPair 1 56) 1
  · change directData.holoMaps[57]!.pairNumbers[0]! = 122
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 122 (sortPair 1 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 56) 8 0 1 3 57
      masks001 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[0]! = 1
    rw [holo_signs_code057]
    decide
  · exact Or.inl rfl

theorem holo_row_code057_index001 :
    HoloNaturalRow directData (57 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 57 1 1593 (sortPair 30 48) 1
  · change directData.holoMaps[57]!.pairNumbers[1]! = 1593
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1593 (sortPair 30 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 48) 0 2 9 1 57
      masks030 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[1]! = 1
    rw [holo_signs_code057]
    decide
  · exact Or.inl rfl

theorem holo_row_code057_index002 :
    HoloNaturalRow directData (57 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 57 2 1628 (sortPair 31 47) 1
  · change directData.holoMaps[57]!.pairNumbers[2]! = 1628
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1628 (sortPair 31 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 47) 8 2 1 1 57
      masks031 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[2]! = 1
    rw [holo_signs_code057]
    decide
  · exact Or.inl rfl

theorem holo_row_code057_index003 :
    HoloNaturalRow directData (57 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 57 3 1666 (sortPair 32 50) 1
  · change directData.holoMaps[57]!.pairNumbers[3]! = 1666
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1666 (sortPair 32 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 50) 8 10 1 9 57
      masks032 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[3]! = 1
    rw [holo_signs_code057]
    decide
  · exact Or.inl rfl

theorem holo_row_code057_index004 :
    HoloNaturalRow directData (57 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 57 4 1699 (sortPair 33 49) 1
  · change directData.holoMaps[57]!.pairNumbers[4]! = 1699
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1699 (sortPair 33 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 49) 0 10 9 9 57
      masks033 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[4]! = 1
    rw [holo_signs_code057]
    decide
  · exact Or.inl rfl

theorem holo_row_code057_index005 :
    HoloNaturalRow directData (57 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 57 5 1362 (sortPair 24 54) (-1)
  · change directData.holoMaps[57]!.pairNumbers[5]! = 1362
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1362 (sortPair 24 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 54) 10 2 3 1 57
      masks024 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[5]! = (-1)
    rw [holo_signs_code057]
    decide
  · exact Or.inr rfl

theorem holo_row_code057_index006 :
    HoloNaturalRow directData (57 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 57 6 1041 (sortPair 17 55) (-1)
  · change directData.holoMaps[57]!.pairNumbers[6]! = 1041
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1041 (sortPair 17 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 55) 10 0 3 3 57
      masks017 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[6]! = (-1)
    rw [holo_signs_code057]
    decide
  · exact Or.inr rfl

theorem holo_row_code057_index007 :
    HoloNaturalRow directData (57 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 57 7 1871 (sortPair 38 66) (-1)
  · change directData.holoMaps[57]!.pairNumbers[7]! = 1871
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 1871 (sortPair 38 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 66) 9 0 0 3 57
      masks038 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[7]! = (-1)
    rw [holo_signs_code057]
    decide
  · exact Or.inr rfl

theorem holo_row_code057_index008 :
    HoloNaturalRow directData (57 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 57 8 2059 (sortPair 46 58) (-1)
  · change directData.holoMaps[57]!.pairNumbers[8]! = 2059
    rw [holo_numbers_code057]
    decide
  · exact row_decode_of_list_query directData 2059 (sortPair 46 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 58) 1 2 8 1 57
      masks046 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[57]!.signs[8]! = (-1)
    rw [holo_signs_code057]
    decide
  · exact Or.inr rfl

theorem holo_rows_code057 :
    ∀ i : Fin ((holoCoordinates directData).gram 57).dimension,
      HoloRowSound directData (57 : Fin 256) i := by
  apply holo_rows_of_natural directData 57 9 holo_dimension_code057
  intro j
  fin_cases j
  · exact holo_row_code057_index000
  · exact holo_row_code057_index001
  · exact holo_row_code057_index002
  · exact holo_row_code057_index003
  · exact holo_row_code057_index004
  · exact holo_row_code057_index005
  · exact holo_row_code057_index006
  · exact holo_row_code057_index007
  · exact holo_row_code057_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
