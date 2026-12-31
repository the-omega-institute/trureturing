/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode055/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code055 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode055/Rows000To008.holo_rows_code055
   digest: Exact holo_rows_code055 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code055Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code055_index000 :
    HoloNaturalRow directData (55 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 55 0 313 (sortPair 4 55) 1
  · change directData.holoMaps[55]!.pairNumbers[0]! = 313
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 313 (sortPair 4 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 55) 4 0 3 3 55
      masks004 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[0]! = 1
    rw [holo_signs_code055]
    decide
  · exact Or.inl rfl

theorem holo_row_code055_index001 :
    HoloNaturalRow directData (55 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 55 1 1316 (sortPair 23 51) 1
  · change directData.holoMaps[55]!.pairNumbers[1]! = 1316
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1316 (sortPair 23 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 51) 2 2 5 1 55
      masks023 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[1]! = 1
    rw [holo_signs_code055]
    decide
  · exact Or.inl rfl

theorem holo_row_code055_index002 :
    HoloNaturalRow directData (55 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 55 2 1478 (sortPair 27 47) 1
  · change directData.holoMaps[55]!.pairNumbers[2]! = 1478
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1478 (sortPair 27 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 47) 6 2 1 1 55
      masks027 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[2]! = 1
    rw [holo_signs_code055]
    decide
  · exact Or.inl rfl

theorem holo_row_code055_index003 :
    HoloNaturalRow directData (55 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 55 3 1523 (sortPair 28 53) 1
  · change directData.holoMaps[55]!.pairNumbers[3]! = 1523
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1523 (sortPair 28 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 53) 6 6 1 5 55
      masks028 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[3]! = 1
    rw [holo_signs_code055]
    decide
  · exact Or.inl rfl

theorem holo_row_code055_index004 :
    HoloNaturalRow directData (55 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 55 4 1560 (sortPair 29 52) 1
  · change directData.holoMaps[55]!.pairNumbers[4]! = 1560
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1560 (sortPair 29 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 52) 2 6 5 5 55
      masks029 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[4]! = 1
    rw [holo_signs_code055]
    decide
  · exact Or.inl rfl

theorem holo_row_code055_index005 :
    HoloNaturalRow directData (55 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 55 5 1186 (sortPair 20 56) (-1)
  · change directData.holoMaps[55]!.pairNumbers[5]! = 1186
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1186 (sortPair 20 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 56) 6 0 1 3 55
      masks020 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[5]! = (-1)
    rw [holo_signs_code055]
    decide
  · exact Or.inr rfl

theorem holo_row_code055_index006 :
    HoloNaturalRow directData (55 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 55 6 1737 (sortPair 34 54) (-1)
  · change directData.holoMaps[55]!.pairNumbers[6]! = 1737
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1737 (sortPair 34 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 54) 4 2 3 1 55
      masks034 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[6]! = (-1)
    rw [holo_signs_code055]
    decide
  · exact Or.inr rfl

theorem holo_row_code055_index007 :
    HoloNaturalRow directData (55 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 55 7 1951 (sortPair 41 65) (-1)
  · change directData.holoMaps[55]!.pairNumbers[7]! = 1951
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 1951 (sortPair 41 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 65) 5 0 2 3 55
      masks041 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[7]! = (-1)
    rw [holo_signs_code055]
    decide
  · exact Or.inr rfl

theorem holo_row_code055_index008 :
    HoloNaturalRow directData (55 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 55 8 2041 (sortPair 45 61) (-1)
  · change directData.holoMaps[55]!.pairNumbers[8]! = 2041
    rw [holo_numbers_code055]
    decide
  · exact row_decode_of_list_query directData 2041 (sortPair 45 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 61) 3 2 4 1 55
      masks045 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[55]!.signs[8]! = (-1)
    rw [holo_signs_code055]
    decide
  · exact Or.inr rfl

theorem holo_rows_code055 :
    ∀ i : Fin ((holoCoordinates directData).gram 55).dimension,
      HoloRowSound directData (55 : Fin 256) i := by
  apply holo_rows_of_natural directData 55 9 holo_dimension_code055
  intro j
  fin_cases j
  · exact holo_row_code055_index000
  · exact holo_row_code055_index001
  · exact holo_row_code055_index002
  · exact holo_row_code055_index003
  · exact holo_row_code055_index004
  · exact holo_row_code055_index005
  · exact holo_row_code055_index006
  · exact holo_row_code055_index007
  · exact holo_row_code055_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
