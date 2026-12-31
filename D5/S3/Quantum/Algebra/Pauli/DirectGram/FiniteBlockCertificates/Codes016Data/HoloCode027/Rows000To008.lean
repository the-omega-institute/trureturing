/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode027/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code027 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode027/Rows000To008.holo_rows_code027
   digest: Exact holo_rows_code027 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code027Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code027_index000 :
    HoloNaturalRow directData (27 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 27 0 120 (sortPair 1 54) 1
  · change directData.holoMaps[27]!.pairNumbers[0]! = 120
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 120 (sortPair 1 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 54) 8 0 3 1 27
      masks001 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[0]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index001 :
    HoloNaturalRow directData (27 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 27 1 984 (sortPair 16 48) 1
  · change directData.holoMaps[27]!.pairNumbers[1]! = 984
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 984 (sortPair 16 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 48) 2 0 9 1 27
      masks016 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[1]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index002 :
    HoloNaturalRow directData (27 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 27 2 1033 (sortPair 17 47) 1
  · change directData.holoMaps[27]!.pairNumbers[2]! = 1033
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 1033 (sortPair 17 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 47) 10 0 1 1 27
      masks017 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[2]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index003 :
    HoloNaturalRow directData (27 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 27 3 1085 (sortPair 18 50) 1
  · change directData.holoMaps[27]!.pairNumbers[3]! = 1085
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 1085 (sortPair 18 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 50) 10 8 1 9 27
      masks018 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[3]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index004 :
    HoloNaturalRow directData (27 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 27 4 1132 (sortPair 19 49) 1
  · change directData.holoMaps[27]!.pairNumbers[4]! = 1132
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 1132 (sortPair 19 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 49) 2 8 9 9 27
      masks019 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[4]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index005 :
    HoloNaturalRow directData (27 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 27 5 1364 (sortPair 24 56) 1
  · change directData.holoMaps[27]!.pairNumbers[5]! = 1364
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 1364 (sortPair 24 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 56) 10 2 1 3 27
      masks024 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[5]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index006 :
    HoloNaturalRow directData (27 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 27 6 1636 (sortPair 31 55) 1
  · change directData.holoMaps[27]!.pairNumbers[6]! = 1636
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 1636 (sortPair 31 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 55) 8 2 3 3 27
      masks031 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[6]! = 1
    rw [holo_signs_code027]
    decide
  · exact Or.inl rfl

theorem holo_row_code027_index007 :
    HoloNaturalRow directData (27 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 27 7 1869 (sortPair 38 64) (-1)
  · change directData.holoMaps[27]!.pairNumbers[7]! = 1869
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 1869 (sortPair 38 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 64) 9 0 2 1 27
      masks038 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[7]! = (-1)
    rw [holo_signs_code027]
    decide
  · exact Or.inr rfl

theorem holo_row_code027_index008 :
    HoloNaturalRow directData (27 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 27 8 2016 (sortPair 44 58) (-1)
  · change directData.holoMaps[27]!.pairNumbers[8]! = 2016
    rw [holo_numbers_code027]
    decide
  · exact row_decode_of_list_query directData 2016 (sortPair 44 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 58) 3 0 8 1 27
      masks044 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[27]!.signs[8]! = (-1)
    rw [holo_signs_code027]
    decide
  · exact Or.inr rfl

theorem holo_rows_code027 :
    ∀ i : Fin ((holoCoordinates directData).gram 27).dimension,
      HoloRowSound directData (27 : Fin 256) i := by
  apply holo_rows_of_natural directData 27 9 holo_dimension_code027
  intro j
  fin_cases j
  · exact holo_row_code027_index000
  · exact holo_row_code027_index001
  · exact holo_row_code027_index002
  · exact holo_row_code027_index003
  · exact holo_row_code027_index004
  · exact holo_row_code027_index005
  · exact holo_row_code027_index006
  · exact holo_row_code027_index007
  · exact holo_row_code027_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
