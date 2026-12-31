/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode026/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code026 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode026/Rows000To008.holo_rows_code026
   digest: Exact holo_rows_code026 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code026Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code026_index000 :
    HoloNaturalRow directData (26 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 26 0 130 (sortPair 1 64) 1
  · change directData.holoMaps[26]!.pairNumbers[0]! = 130
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 130 (sortPair 1 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 64) 8 0 2 1 26
      masks001 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[0]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index001 :
    HoloNaturalRow directData (26 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 26 1 994 (sortPair 16 58) 1
  · change directData.holoMaps[26]!.pairNumbers[1]! = 994
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 994 (sortPair 16 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 58) 2 0 8 1 26
      masks016 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[1]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index002 :
    HoloNaturalRow directData (26 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 26 2 1043 (sortPair 17 57) 1
  · change directData.holoMaps[26]!.pairNumbers[2]! = 1043
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 1043 (sortPair 17 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 57) 10 0 0 1 26
      masks017 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[2]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index003 :
    HoloNaturalRow directData (26 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 26 3 1095 (sortPair 18 60) 1
  · change directData.holoMaps[26]!.pairNumbers[3]! = 1095
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 1095 (sortPair 18 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 60) 10 8 0 9 26
      masks018 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[3]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index004 :
    HoloNaturalRow directData (26 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 26 4 1142 (sortPair 19 59) 1
  · change directData.holoMaps[26]!.pairNumbers[4]! = 1142
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 1142 (sortPair 19 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 59) 2 8 8 9 26
      masks019 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[4]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index005 :
    HoloNaturalRow directData (26 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 26 5 1374 (sortPair 24 66) 1
  · change directData.holoMaps[26]!.pairNumbers[5]! = 1374
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 1374 (sortPair 24 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 66) 10 2 0 3 26
      masks024 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[5]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index006 :
    HoloNaturalRow directData (26 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 26 6 1646 (sortPair 31 65) 1
  · change directData.holoMaps[26]!.pairNumbers[6]! = 1646
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 1646 (sortPair 31 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 65) 8 2 2 3 26
      masks031 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[6]! = 1
    rw [holo_signs_code026]
    decide
  · exact Or.inl rfl

theorem holo_row_code026_index007 :
    HoloNaturalRow directData (26 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 26 7 2006 (sortPair 44 48) (-1)
  · change directData.holoMaps[26]!.pairNumbers[7]! = 2006
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 2006 (sortPair 44 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 48) 3 0 9 1 26
      masks044 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[7]! = (-1)
    rw [holo_signs_code026]
    decide
  · exact Or.inr rfl

theorem holo_row_code026_index008 :
    HoloNaturalRow directData (26 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 26 8 1859 (sortPair 38 54) (-1)
  · change directData.holoMaps[26]!.pairNumbers[8]! = 1859
    rw [holo_numbers_code026]
    decide
  · exact row_decode_of_list_query directData 1859 (sortPair 38 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 54) 9 0 3 1 26
      masks038 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[26]!.signs[8]! = (-1)
    rw [holo_signs_code026]
    decide
  · exact Or.inr rfl

theorem holo_rows_code026 :
    ∀ i : Fin ((holoCoordinates directData).gram 26).dimension,
      HoloRowSound directData (26 : Fin 256) i := by
  apply holo_rows_of_natural directData 26 9 holo_dimension_code026
  intro j
  fin_cases j
  · exact holo_row_code026_index000
  · exact holo_row_code026_index001
  · exact holo_row_code026_index002
  · exact holo_row_code026_index003
  · exact holo_row_code026_index004
  · exact holo_row_code026_index005
  · exact holo_row_code026_index006
  · exact holo_row_code026_index007
  · exact holo_row_code026_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
