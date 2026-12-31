/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode147/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code147 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode147/Rows000To008.holo_rows_code147
   digest: Exact holo_rows_code147 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code147Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code147_index000 :
    HoloNaturalRow directData (147 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 147 0 249 (sortPair 3 54) 1
  · change directData.holoMaps[147]!.pairNumbers[0]! = 249
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 249 (sortPair 3 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 54) 0 8 3 1 147
      masks003 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[0]! = 1
    rw [holo_signs_code147]
    decide
  · exact Or.inl rfl

theorem holo_row_code147_index001 :
    HoloNaturalRow directData (147 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 147 1 986 (sortPair 16 50) 1
  · change directData.holoMaps[147]!.pairNumbers[1]! = 986
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 986 (sortPair 16 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 50) 2 0 1 9 147
      masks016 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[1]! = 1
    rw [holo_signs_code147]
    decide
  · exact Or.inl rfl

theorem holo_row_code147_index002 :
    HoloNaturalRow directData (147 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 147 2 1130 (sortPair 19 47) 1
  · change directData.holoMaps[147]!.pairNumbers[2]! = 1130
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 1130 (sortPair 19 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 47) 2 8 1 1 147
      masks019 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[2]! = 1
    rw [holo_signs_code147]
    decide
  · exact Or.inl rfl

theorem holo_row_code147_index003 :
    HoloNaturalRow directData (147 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 147 3 1083 (sortPair 18 48) (-1)
  · change directData.holoMaps[147]!.pairNumbers[3]! = 1083
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 1083 (sortPair 18 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 48) 10 8 9 1 147
      masks018 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[3]! = (-1)
    rw [holo_signs_code147]
    decide
  · exact Or.inr rfl

theorem holo_row_code147_index004 :
    HoloNaturalRow directData (147 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 147 4 1035 (sortPair 17 49) (-1)
  · change directData.holoMaps[147]!.pairNumbers[4]! = 1035
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 1035 (sortPair 17 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 49) 10 0 9 9 147
      masks017 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[4]! = (-1)
    rw [holo_signs_code147]
    decide
  · exact Or.inr rfl

theorem holo_row_code147_index005 :
    HoloNaturalRow directData (147 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 147 5 1447 (sortPair 26 56) 1
  · change directData.holoMaps[147]!.pairNumbers[5]! = 1447
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 1447 (sortPair 26 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 56) 2 10 1 3 147
      masks026 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[5]! = 1
    rw [holo_signs_code147]
    decide
  · exact Or.inl rfl

theorem holo_row_code147_index006 :
    HoloNaturalRow directData (147 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 147 6 1705 (sortPair 33 55) 1
  · change directData.holoMaps[147]!.pairNumbers[6]! = 1705
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 1705 (sortPair 33 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 55) 0 10 3 3 147
      masks033 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[6]! = 1
    rw [holo_signs_code147]
    decide
  · exact Or.inl rfl

theorem holo_row_code147_index007 :
    HoloNaturalRow directData (147 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 147 7 1924 (sortPair 40 64) (-1)
  · change directData.holoMaps[147]!.pairNumbers[7]! = 1924
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 1924 (sortPair 40 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 64) 1 8 2 1 147
      masks040 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[7]! = (-1)
    rw [holo_signs_code147]
    decide
  · exact Or.inr rfl

theorem holo_row_code147_index008 :
    HoloNaturalRow directData (147 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 147 8 2018 (sortPair 44 60) (-1)
  · change directData.holoMaps[147]!.pairNumbers[8]! = 2018
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 2018 (sortPair 44 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 60) 3 0 0 9 147
      masks044 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[8]! = (-1)
    rw [holo_signs_code147]
    decide
  · exact Or.inr rfl

theorem holo_rows_code147 :
    ∀ i : Fin ((holoCoordinates directData).gram 147).dimension,
      HoloRowSound directData (147 : Fin 256) i := by
  apply holo_rows_of_natural directData 147 9 holo_dimension_code147
  intro j
  fin_cases j
  · exact holo_row_code147_index000
  · exact holo_row_code147_index001
  · exact holo_row_code147_index002
  · exact holo_row_code147_index003
  · exact holo_row_code147_index004
  · exact holo_row_code147_index005
  · exact holo_row_code147_index006
  · exact holo_row_code147_index007
  · exact holo_row_code147_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
