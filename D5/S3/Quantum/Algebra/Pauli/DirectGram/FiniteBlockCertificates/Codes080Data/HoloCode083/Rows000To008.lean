/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode083/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code083 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode083/Rows000To008.holo_rows_code083
   digest: Exact holo_rows_code083 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code083Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code083_index000 :
    HoloNaturalRow directData (83 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 83 0 780 (sortPair 12 54) 1
  · change directData.holoMaps[83]!.pairNumbers[0]! = 780
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 780 (sortPair 12 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 54) 0 4 3 1 83
      masks012 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[0]! = 1
    rw [holo_signs_code083]
    decide
  · exact Or.inl rfl

theorem holo_row_code083_index001 :
    HoloNaturalRow directData (83 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 83 1 989 (sortPair 16 53) 1
  · change directData.holoMaps[83]!.pairNumbers[1]! = 989
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 989 (sortPair 16 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 53) 2 0 1 5 83
      masks016 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[1]! = 1
    rw [holo_signs_code083]
    decide
  · exact Or.inl rfl

theorem holo_row_code083_index002 :
    HoloNaturalRow directData (83 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 83 2 1268 (sortPair 22 47) 1
  · change directData.holoMaps[83]!.pairNumbers[2]! = 1268
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 1268 (sortPair 22 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 47) 2 4 1 1 83
      masks022 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[2]! = 1
    rw [holo_signs_code083]
    decide
  · exact Or.inl rfl

theorem holo_row_code083_index003 :
    HoloNaturalRow directData (83 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 83 3 1227 (sortPair 21 51) (-1)
  · change directData.holoMaps[83]!.pairNumbers[3]! = 1227
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 1227 (sortPair 21 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 51) 6 4 5 1 83
      masks021 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[3]! = (-1)
    rw [holo_signs_code083]
    decide
  · exact Or.inr rfl

theorem holo_row_code083_index004 :
    HoloNaturalRow directData (83 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 83 4 1182 (sortPair 20 52) (-1)
  · change directData.holoMaps[83]!.pairNumbers[4]! = 1182
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 1182 (sortPair 20 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 52) 6 0 5 5 83
      masks020 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[4]! = (-1)
    rw [holo_signs_code083]
    decide
  · exact Or.inr rfl

theorem holo_row_code083_index005 :
    HoloNaturalRow directData (83 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 83 5 1564 (sortPair 29 56) 1
  · change directData.holoMaps[83]!.pairNumbers[5]! = 1564
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 1564 (sortPair 29 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 56) 2 6 1 3 83
      masks029 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[5]! = 1
    rw [holo_signs_code083]
    decide
  · exact Or.inl rfl

theorem holo_row_code083_index006 :
    HoloNaturalRow directData (83 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 83 6 1801 (sortPair 36 55) 1
  · change directData.holoMaps[83]!.pairNumbers[6]! = 1801
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 1801 (sortPair 36 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 55) 0 6 3 3 83
      masks036 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[6]! = 1
    rw [holo_signs_code083]
    decide
  · exact Or.inl rfl

theorem holo_row_code083_index007 :
    HoloNaturalRow directData (83 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 83 7 1999 (sortPair 43 64) (-1)
  · change directData.holoMaps[83]!.pairNumbers[7]! = 1999
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 1999 (sortPair 43 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 64) 1 4 2 1 83
      masks043 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[7]! = (-1)
    rw [holo_signs_code083]
    decide
  · exact Or.inr rfl

theorem holo_row_code083_index008 :
    HoloNaturalRow directData (83 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 83 8 2021 (sortPair 44 63) (-1)
  · change directData.holoMaps[83]!.pairNumbers[8]! = 2021
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 2021 (sortPair 44 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 63) 3 0 0 5 83
      masks044 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[8]! = (-1)
    rw [holo_signs_code083]
    decide
  · exact Or.inr rfl

theorem holo_rows_code083 :
    ∀ i : Fin ((holoCoordinates directData).gram 83).dimension,
      HoloRowSound directData (83 : Fin 256) i := by
  apply holo_rows_of_natural directData 83 9 holo_dimension_code083
  intro j
  fin_cases j
  · exact holo_row_code083_index000
  · exact holo_row_code083_index001
  · exact holo_row_code083_index002
  · exact holo_row_code083_index003
  · exact holo_row_code083_index004
  · exact holo_row_code083_index005
  · exact holo_row_code083_index006
  · exact holo_row_code083_index007
  · exact holo_row_code083_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
