/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode213/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code213 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode213/Rows000To008.holo_rows_code213
   digest: Exact holo_rows_code213 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code213Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code213_index000 :
    HoloNaturalRow directData (213 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 213 0 247 (sortPair 3 52) 1
  · change directData.holoMaps[213]!.pairNumbers[0]! = 247
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 247 (sortPair 3 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 52) 0 8 5 5 213
      masks003 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[0]! = 1
    rw [holo_signs_code213]
    decide
  · exact Or.inl rfl

theorem holo_row_code213_index001 :
    HoloNaturalRow directData (213 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 213 1 550 (sortPair 8 50) 1
  · change directData.holoMaps[213]!.pairNumbers[1]! = 550
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 550 (sortPair 8 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 50) 4 4 1 9 213
      masks008 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[1]! = 1
    rw [holo_signs_code213]
    decide
  · exact Or.inl rfl

theorem holo_row_code213_index002 :
    HoloNaturalRow directData (213 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 213 2 718 (sortPair 11 47) 1
  · change directData.holoMaps[213]!.pairNumbers[2]! = 718
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 718 (sortPair 11 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 47) 4 12 1 1 213
      masks011 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[2]! = 1
    rw [holo_signs_code213]
    decide
  · exact Or.inl rfl

theorem holo_row_code213_index003 :
    HoloNaturalRow directData (213 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 213 3 663 (sortPair 10 48) (-1)
  · change directData.holoMaps[213]!.pairNumbers[3]! = 663
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 663 (sortPair 10 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 48) 12 12 9 1 213
      masks010 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[3]! = (-1)
    rw [holo_signs_code213]
    decide
  · exact Or.inr rfl

theorem holo_row_code213_index004 :
    HoloNaturalRow directData (213 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 213 4 607 (sortPair 9 49) (-1)
  · change directData.holoMaps[213]!.pairNumbers[4]! = 607
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 607 (sortPair 9 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 49) 12 4 9 9 213
      masks009 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[4]! = (-1)
    rw [holo_signs_code213]
    decide
  · exact Or.inr rfl

theorem holo_row_code213_index005 :
    HoloNaturalRow directData (213 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 213 5 494 (sortPair 7 53) (-1)
  · change directData.holoMaps[213]!.pairNumbers[5]! = 494
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 494 (sortPair 7 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 53) 4 8 1 5 213
      masks007 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[5]! = (-1)
    rw [holo_signs_code213]
    decide
  · exact Or.inr rfl

theorem holo_row_code213_index006 :
    HoloNaturalRow directData (213 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 213 6 936 (sortPair 15 51) (-1)
  · change directData.holoMaps[213]!.pairNumbers[6]! = 936
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 936 (sortPair 15 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 51) 0 12 5 1 213
      masks015 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[6]! = (-1)
    rw [holo_signs_code213]
    decide
  · exact Or.inr rfl

theorem holo_row_code213_index007 :
    HoloNaturalRow directData (213 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 213 7 1922 (sortPair 40 62) (-1)
  · change directData.holoMaps[213]!.pairNumbers[7]! = 1922
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 1922 (sortPair 40 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 62) 1 8 4 5 213
      masks040 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[7]! = (-1)
    rw [holo_signs_code213]
    decide
  · exact Or.inr rfl

theorem holo_row_code213_index008 :
    HoloNaturalRow directData (213 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 213 8 1971 (sortPair 42 60) (-1)
  · change directData.holoMaps[213]!.pairNumbers[8]! = 1971
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 1971 (sortPair 42 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 60) 5 4 0 9 213
      masks042 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[8]! = (-1)
    rw [holo_signs_code213]
    decide
  · exact Or.inr rfl

theorem holo_rows_code213 :
    ∀ i : Fin ((holoCoordinates directData).gram 213).dimension,
      HoloRowSound directData (213 : Fin 256) i := by
  apply holo_rows_of_natural directData 213 9 holo_dimension_code213
  intro j
  fin_cases j
  · exact holo_row_code213_index000
  · exact holo_row_code213_index001
  · exact holo_row_code213_index002
  · exact holo_row_code213_index003
  · exact holo_row_code213_index004
  · exact holo_row_code213_index005
  · exact holo_row_code213_index006
  · exact holo_row_code213_index007
  · exact holo_row_code213_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
