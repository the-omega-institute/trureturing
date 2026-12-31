/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode054/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code054 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode054/Rows000To008.holo_rows_code054
   digest: Exact holo_rows_code054 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code054Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code054_index000 :
    HoloNaturalRow directData (54 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 54 0 323 (sortPair 4 65) 1
  · change directData.holoMaps[54]!.pairNumbers[0]! = 323
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 323 (sortPair 4 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 65) 4 0 2 3 54
      masks004 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[0]! = 1
    rw [holo_signs_code054]
    decide
  · exact Or.inl rfl

theorem holo_row_code054_index001 :
    HoloNaturalRow directData (54 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 54 1 1326 (sortPair 23 61) 1
  · change directData.holoMaps[54]!.pairNumbers[1]! = 1326
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1326 (sortPair 23 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 61) 2 2 4 1 54
      masks023 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[1]! = 1
    rw [holo_signs_code054]
    decide
  · exact Or.inl rfl

theorem holo_row_code054_index002 :
    HoloNaturalRow directData (54 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 54 2 1488 (sortPair 27 57) 1
  · change directData.holoMaps[54]!.pairNumbers[2]! = 1488
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1488 (sortPair 27 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 57) 6 2 0 1 54
      masks027 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[2]! = 1
    rw [holo_signs_code054]
    decide
  · exact Or.inl rfl

theorem holo_row_code054_index003 :
    HoloNaturalRow directData (54 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 54 3 1533 (sortPair 28 63) 1
  · change directData.holoMaps[54]!.pairNumbers[3]! = 1533
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1533 (sortPair 28 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 63) 6 6 0 5 54
      masks028 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[3]! = 1
    rw [holo_signs_code054]
    decide
  · exact Or.inl rfl

theorem holo_row_code054_index004 :
    HoloNaturalRow directData (54 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 54 4 1570 (sortPair 29 62) 1
  · change directData.holoMaps[54]!.pairNumbers[4]! = 1570
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1570 (sortPair 29 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 62) 2 6 4 5 54
      masks029 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[4]! = 1
    rw [holo_signs_code054]
    decide
  · exact Or.inl rfl

theorem holo_row_code054_index005 :
    HoloNaturalRow directData (54 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 54 5 1196 (sortPair 20 66) (-1)
  · change directData.holoMaps[54]!.pairNumbers[5]! = 1196
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1196 (sortPair 20 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 66) 6 0 0 3 54
      masks020 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[5]! = (-1)
    rw [holo_signs_code054]
    decide
  · exact Or.inr rfl

theorem holo_row_code054_index006 :
    HoloNaturalRow directData (54 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 54 6 1747 (sortPair 34 64) (-1)
  · change directData.holoMaps[54]!.pairNumbers[6]! = 1747
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1747 (sortPair 34 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 64) 4 2 2 1 54
      masks034 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[6]! = (-1)
    rw [holo_signs_code054]
    decide
  · exact Or.inr rfl

theorem holo_row_code054_index007 :
    HoloNaturalRow directData (54 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 54 7 2031 (sortPair 45 51) (-1)
  · change directData.holoMaps[54]!.pairNumbers[7]! = 2031
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 2031 (sortPair 45 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 51) 3 2 5 1 54
      masks045 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[7]! = (-1)
    rw [holo_signs_code054]
    decide
  · exact Or.inr rfl

theorem holo_row_code054_index008 :
    HoloNaturalRow directData (54 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 54 8 1941 (sortPair 41 55) (-1)
  · change directData.holoMaps[54]!.pairNumbers[8]! = 1941
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1941 (sortPair 41 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 55) 5 0 3 3 54
      masks041 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[8]! = (-1)
    rw [holo_signs_code054]
    decide
  · exact Or.inr rfl

theorem holo_rows_code054 :
    ∀ i : Fin ((holoCoordinates directData).gram 54).dimension,
      HoloRowSound directData (54 : Fin 256) i := by
  apply holo_rows_of_natural directData 54 9 holo_dimension_code054
  intro j
  fin_cases j
  · exact holo_row_code054_index000
  · exact holo_row_code054_index001
  · exact holo_row_code054_index002
  · exact holo_row_code054_index003
  · exact holo_row_code054_index004
  · exact holo_row_code054_index005
  · exact holo_row_code054_index006
  · exact holo_row_code054_index007
  · exact holo_row_code054_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
