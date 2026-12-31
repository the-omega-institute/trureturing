/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode085/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code085 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode085/Rows000To013.holo_rows_code085
   digest: Exact holo_rows_code085 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code085Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code085_index000 :
    HoloNaturalRow directData (85 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 85 0 52 (sortPair 0 52) 1
  · change directData.holoMaps[85]!.pairNumbers[0]! = 52
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 52 (sortPair 0 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 52) 0 0 5 5 85
      masks000 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[0]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index001 :
    HoloNaturalRow directData (85 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 85 1 547 (sortPair 8 47) 1
  · change directData.holoMaps[85]!.pairNumbers[1]! = 547
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 547 (sortPair 8 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 47) 4 4 1 1 85
      masks008 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[1]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index002 :
    HoloNaturalRow directData (85 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 85 2 606 (sortPair 9 48) 1
  · change directData.holoMaps[85]!.pairNumbers[2]! = 606
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 606 (sortPair 9 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 48) 12 4 9 1 85
      masks009 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[2]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index003 :
    HoloNaturalRow directData (85 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 85 3 664 (sortPair 10 49) 1
  · change directData.holoMaps[85]!.pairNumbers[3]! = 664
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 664 (sortPair 10 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 49) 12 12 9 9 85
      masks010 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[3]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index004 :
    HoloNaturalRow directData (85 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 85 4 721 (sortPair 11 50) 1
  · change directData.holoMaps[85]!.pairNumbers[4]! = 721
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 721 (sortPair 11 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 50) 4 12 1 9 85
      masks011 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[4]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index005 :
    HoloNaturalRow directData (85 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 85 5 1230 (sortPair 21 54) 1
  · change directData.holoMaps[85]!.pairNumbers[5]! = 1230
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1230 (sortPair 21 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 54) 6 4 3 1 85
      masks021 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[5]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index006 :
    HoloNaturalRow directData (85 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 85 6 1525 (sortPair 28 55) 1
  · change directData.holoMaps[85]!.pairNumbers[6]! = 1525
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1525 (sortPair 28 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 55) 6 6 3 3 85
      masks028 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[6]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index007 :
    HoloNaturalRow directData (85 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 85 7 1771 (sortPair 35 56) 1
  · change directData.holoMaps[85]!.pairNumbers[7]! = 1771
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1771 (sortPair 35 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 56) 4 6 1 3 85
      masks035 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[7]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index008 :
    HoloNaturalRow directData (85 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 85 8 311 (sortPair 4 53) (-1)
  · change directData.holoMaps[85]!.pairNumbers[8]! = 311
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 311 (sortPair 4 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 53) 4 0 1 5 85
      masks004 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[8]! = (-1)
    rw [holo_signs_code085]
    decide
  · exact Or.inr rfl

theorem holo_row_code085_index009 :
    HoloNaturalRow directData (85 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 85 9 777 (sortPair 12 51) (-1)
  · change directData.holoMaps[85]!.pairNumbers[9]! = 777
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 777 (sortPair 12 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 51) 0 4 5 1 85
      masks012 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[9]! = (-1)
    rw [holo_signs_code085]
    decide
  · exact Or.inr rfl

theorem holo_row_code085_index010 :
    HoloNaturalRow directData (85 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 85 10 1838 (sortPair 37 62) (-1)
  · change directData.holoMaps[85]!.pairNumbers[10]! = 1838
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1838 (sortPair 37 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 62) 1 0 4 5 85
      masks037 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[10]! = (-1)
    rw [holo_signs_code085]
    decide
  · exact Or.inr rfl

theorem holo_row_code085_index011 :
    HoloNaturalRow directData (85 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 85 11 1968 (sortPair 42 57) (-1)
  · change directData.holoMaps[85]!.pairNumbers[11]! = 1968
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1968 (sortPair 42 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 57) 5 4 0 1 85
      masks042 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[11]! = (-1)
    rw [holo_signs_code085]
    decide
  · exact Or.inr rfl

theorem holo_row_code085_index012 :
    HoloNaturalRow directData (85 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 85 12 1949 (sortPair 41 63) 1
  · change directData.holoMaps[85]!.pairNumbers[12]! = 1949
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1949 (sortPair 41 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 63) 5 0 0 5 85
      masks041 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[12]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_row_code085_index013 :
    HoloNaturalRow directData (85 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 85 13 1996 (sortPair 43 61) 1
  · change directData.holoMaps[85]!.pairNumbers[13]! = 1996
    rw [holo_numbers_code085]
    decide
  · exact row_decode_of_list_query directData 1996 (sortPair 43 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 61) 1 4 4 1 85
      masks043 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[85]!.signs[13]! = 1
    rw [holo_signs_code085]
    decide
  · exact Or.inl rfl

theorem holo_rows_code085 :
    ∀ i : Fin ((holoCoordinates directData).gram 85).dimension,
      HoloRowSound directData (85 : Fin 256) i := by
  apply holo_rows_of_natural directData 85 14 holo_dimension_code085
  intro j
  fin_cases j
  · exact holo_row_code085_index000
  · exact holo_row_code085_index001
  · exact holo_row_code085_index002
  · exact holo_row_code085_index003
  · exact holo_row_code085_index004
  · exact holo_row_code085_index005
  · exact holo_row_code085_index006
  · exact holo_row_code085_index007
  · exact holo_row_code085_index008
  · exact holo_row_code085_index009
  · exact holo_row_code085_index010
  · exact holo_row_code085_index011
  · exact holo_row_code085_index012
  · exact holo_row_code085_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
