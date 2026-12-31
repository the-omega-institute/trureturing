/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode220/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code220 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode220/Rows000To008.holo_rows_code220
   digest: Exact holo_rows_code220 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code220Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code220_index000 :
    HoloNaturalRow directData (220 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 220 0 193 (sortPair 2 62) 1
  · change directData.holoMaps[220]!.pairNumbers[0]! = 193
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 193 (sortPair 2 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 62) 8 8 4 5 220
      masks002 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[0]! = 1
    rw [holo_signs_code220]
    decide
  · exact Or.inl rfl

theorem holo_row_code220_index001 :
    HoloNaturalRow directData (220 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 220 1 559 (sortPair 8 59) 1
  · change directData.holoMaps[220]!.pairNumbers[1]! = 559
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 559 (sortPair 8 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 59) 4 4 8 9 220
      masks008 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[1]! = 1
    rw [holo_signs_code220]
    decide
  · exact Or.inl rfl

theorem holo_row_code220_index002 :
    HoloNaturalRow directData (220 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 220 2 672 (sortPair 10 57) 1
  · change directData.holoMaps[220]!.pairNumbers[2]! = 672
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 672 (sortPair 10 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 57) 12 12 0 1 220
      masks010 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[2]! = 1
    rw [holo_signs_code220]
    decide
  · exact Or.inl rfl

theorem holo_row_code220_index003 :
    HoloNaturalRow directData (220 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 220 3 618 (sortPair 9 60) (-1)
  · change directData.holoMaps[220]!.pairNumbers[3]! = 618
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 618 (sortPair 9 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 60) 12 4 0 9 220
      masks009 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[3]! = (-1)
    rw [holo_signs_code220]
    decide
  · exact Or.inr rfl

theorem holo_row_code220_index004 :
    HoloNaturalRow directData (220 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 220 4 729 (sortPair 11 58) (-1)
  · change directData.holoMaps[220]!.pairNumbers[4]! = 729
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 729 (sortPair 11 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 58) 4 12 8 1 220
      masks011 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[4]! = (-1)
    rw [holo_signs_code220]
    decide
  · exact Or.inr rfl

theorem holo_row_code220_index005 :
    HoloNaturalRow directData (220 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 220 5 444 (sortPair 6 63) (-1)
  · change directData.holoMaps[220]!.pairNumbers[5]! = 444
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 444 (sortPair 6 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 63) 12 8 0 5 220
      masks006 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[5]! = (-1)
    rw [holo_signs_code220]
    decide
  · exact Or.inr rfl

theorem holo_row_code220_index006 :
    HoloNaturalRow directData (220 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 220 6 894 (sortPair 14 61) (-1)
  · change directData.holoMaps[220]!.pairNumbers[6]! = 894
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 894 (sortPair 14 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 61) 8 12 4 1 220
      masks014 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[6]! = (-1)
    rw [holo_signs_code220]
    decide
  · exact Or.inr rfl

theorem holo_row_code220_index007 :
    HoloNaturalRow directData (220 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 220 7 1960 (sortPair 42 49) (-1)
  · change directData.holoMaps[220]!.pairNumbers[7]! = 1960
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 1960 (sortPair 42 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 49) 5 4 9 9 220
      masks042 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[7]! = (-1)
    rw [holo_signs_code220]
    decide
  · exact Or.inr rfl

theorem holo_row_code220_index008 :
    HoloNaturalRow directData (220 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 220 8 1885 (sortPair 39 52) (-1)
  · change directData.holoMaps[220]!.pairNumbers[8]! = 1885
    rw [holo_numbers_code220]
    decide
  · exact row_decode_of_list_query directData 1885 (sortPair 39 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 52) 9 8 5 5 220
      masks039 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[220]!.signs[8]! = (-1)
    rw [holo_signs_code220]
    decide
  · exact Or.inr rfl

theorem holo_rows_code220 :
    ∀ i : Fin ((holoCoordinates directData).gram 220).dimension,
      HoloRowSound directData (220 : Fin 256) i := by
  apply holo_rows_of_natural directData 220 9 holo_dimension_code220
  intro j
  fin_cases j
  · exact holo_row_code220_index000
  · exact holo_row_code220_index001
  · exact holo_row_code220_index002
  · exact holo_row_code220_index003
  · exact holo_row_code220_index004
  · exact holo_row_code220_index005
  · exact holo_row_code220_index006
  · exact holo_row_code220_index007
  · exact holo_row_code220_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
