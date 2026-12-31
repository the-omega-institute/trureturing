/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode221/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code221 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode221/Rows000To008.holo_rows_code221
   digest: Exact holo_rows_code221 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code221Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code221_index000 :
    HoloNaturalRow directData (221 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 221 0 183 (sortPair 2 52) 1
  · change directData.holoMaps[221]!.pairNumbers[0]! = 183
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 183 (sortPair 2 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 52) 8 8 5 5 221
      masks002 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[0]! = 1
    rw [holo_signs_code221]
    decide
  · exact Or.inl rfl

theorem holo_row_code221_index001 :
    HoloNaturalRow directData (221 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 221 1 549 (sortPair 8 49) 1
  · change directData.holoMaps[221]!.pairNumbers[1]! = 549
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 549 (sortPair 8 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 49) 4 4 9 9 221
      masks008 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[1]! = 1
    rw [holo_signs_code221]
    decide
  · exact Or.inl rfl

theorem holo_row_code221_index002 :
    HoloNaturalRow directData (221 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 221 2 662 (sortPair 10 47) 1
  · change directData.holoMaps[221]!.pairNumbers[2]! = 662
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 662 (sortPair 10 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 47) 12 12 1 1 221
      masks010 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[2]! = 1
    rw [holo_signs_code221]
    decide
  · exact Or.inl rfl

theorem holo_row_code221_index003 :
    HoloNaturalRow directData (221 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 221 3 608 (sortPair 9 50) (-1)
  · change directData.holoMaps[221]!.pairNumbers[3]! = 608
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 608 (sortPair 9 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 50) 12 4 1 9 221
      masks009 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[3]! = (-1)
    rw [holo_signs_code221]
    decide
  · exact Or.inr rfl

theorem holo_row_code221_index004 :
    HoloNaturalRow directData (221 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 221 4 719 (sortPair 11 48) (-1)
  · change directData.holoMaps[221]!.pairNumbers[4]! = 719
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 719 (sortPair 11 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 48) 4 12 9 1 221
      masks011 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[4]! = (-1)
    rw [holo_signs_code221]
    decide
  · exact Or.inr rfl

theorem holo_row_code221_index005 :
    HoloNaturalRow directData (221 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 221 5 434 (sortPair 6 53) (-1)
  · change directData.holoMaps[221]!.pairNumbers[5]! = 434
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 434 (sortPair 6 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 53) 12 8 1 5 221
      masks006 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[5]! = (-1)
    rw [holo_signs_code221]
    decide
  · exact Or.inr rfl

theorem holo_row_code221_index006 :
    HoloNaturalRow directData (221 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 221 6 884 (sortPair 14 51) (-1)
  · change directData.holoMaps[221]!.pairNumbers[6]! = 884
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 884 (sortPair 14 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 51) 8 12 5 1 221
      masks014 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[6]! = (-1)
    rw [holo_signs_code221]
    decide
  · exact Or.inr rfl

theorem holo_row_code221_index007 :
    HoloNaturalRow directData (221 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 221 7 1895 (sortPair 39 62) (-1)
  · change directData.holoMaps[221]!.pairNumbers[7]! = 1895
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 1895 (sortPair 39 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 62) 9 8 4 5 221
      masks039 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[7]! = (-1)
    rw [holo_signs_code221]
    decide
  · exact Or.inr rfl

theorem holo_row_code221_index008 :
    HoloNaturalRow directData (221 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 221 8 1970 (sortPair 42 59) (-1)
  · change directData.holoMaps[221]!.pairNumbers[8]! = 1970
    rw [holo_numbers_code221]
    decide
  · exact row_decode_of_list_query directData 1970 (sortPair 42 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 59) 5 4 8 9 221
      masks042 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[221]!.signs[8]! = (-1)
    rw [holo_signs_code221]
    decide
  · exact Or.inr rfl

theorem holo_rows_code221 :
    ∀ i : Fin ((holoCoordinates directData).gram 221).dimension,
      HoloRowSound directData (221 : Fin 256) i := by
  apply holo_rows_of_natural directData 221 9 holo_dimension_code221
  intro j
  fin_cases j
  · exact holo_row_code221_index000
  · exact holo_row_code221_index001
  · exact holo_row_code221_index002
  · exact holo_row_code221_index003
  · exact holo_row_code221_index004
  · exact holo_row_code221_index005
  · exact holo_row_code221_index006
  · exact holo_row_code221_index007
  · exact holo_row_code221_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
