/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode082/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code082 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/HoloCode082/Rows000To008.holo_rows_code082
   digest: Exact holo_rows_code082 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.Code082Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code082_index000 :
    HoloNaturalRow directData (82 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 82 0 790 (sortPair 12 64) 1
  · change directData.holoMaps[82]!.pairNumbers[0]! = 790
    rw [holo_numbers_code082]
    decide
  · exact row_decode_of_list_query directData 790 (sortPair 12 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 64) 0 4 2 1 82
      masks012 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[82]!.signs[0]! = 1
    rw [holo_signs_code082]
    decide
  · exact Or.inl rfl

theorem holo_row_code082_index001 :
    HoloNaturalRow directData (82 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 82 1 999 (sortPair 16 63) 1
  · change directData.holoMaps[82]!.pairNumbers[1]! = 999
    rw [holo_numbers_code082]
    decide
  · exact row_decode_of_list_query directData 999 (sortPair 16 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 63) 2 0 0 5 82
      masks016 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[82]!.signs[1]! = 1
    rw [holo_signs_code082]
    decide
  · exact Or.inl rfl

theorem holo_row_code082_index002 :
    HoloNaturalRow directData (82 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 82 2 1278 (sortPair 22 57) 1
  · change directData.holoMaps[82]!.pairNumbers[2]! = 1278
    rw [holo_numbers_code082]
    decide
  · exact row_decode_of_list_query directData 1278 (sortPair 22 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 57) 2 4 0 1 82
      masks022 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[82]!.signs[2]! = 1
    rw [holo_signs_code082]
    decide
  · exact Or.inl rfl

theorem holo_row_code082_index003 :
    HoloNaturalRow directData (82 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 82 3 1237 (sortPair 21 61) (-1)
  · change directData.holoMaps[82]!.pairNumbers[3]! = 1237
    rw [holo_numbers_code082]
    decide
  · exact row_decode_of_list_query directData 1237 (sortPair 21 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 61) 6 4 4 1 82
      masks021 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[82]!.signs[3]! = (-1)
    rw [holo_signs_code082]
    decide
  · exact Or.inr rfl

theorem holo_row_code082_index004 :
    HoloNaturalRow directData (82 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 82 4 1192 (sortPair 20 62) (-1)
  · change directData.holoMaps[82]!.pairNumbers[4]! = 1192
    rw [holo_numbers_code082]
    decide
  · exact row_decode_of_list_query directData 1192 (sortPair 20 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 62) 6 0 4 5 82
      masks020 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[82]!.signs[4]! = (-1)
    rw [holo_signs_code082]
    decide
  · exact Or.inr rfl

theorem holo_row_code082_index005 :
    HoloNaturalRow directData (82 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 82 5 1574 (sortPair 29 66) 1
  · change directData.holoMaps[82]!.pairNumbers[5]! = 1574
    rw [holo_numbers_code082]
    decide
  · exact row_decode_of_list_query directData 1574 (sortPair 29 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 66) 2 6 0 3 82
      masks029 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[82]!.signs[5]! = 1
    rw [holo_signs_code082]
    decide
  · exact Or.inl rfl

theorem holo_row_code082_index006 :
    HoloNaturalRow directData (82 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 82 6 1811 (sortPair 36 65) 1
  · change directData.holoMaps[82]!.pairNumbers[6]! = 1811
    rw [holo_numbers_code082]
    decide
  · exact row_decode_of_list_query directData 1811 (sortPair 36 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 65) 0 6 2 3 82
      masks036 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[82]!.signs[6]! = 1
    rw [holo_signs_code082]
    decide
  · exact Or.inl rfl

theorem holo_row_code082_index007 :
    HoloNaturalRow directData (82 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 82 7 2011 (sortPair 44 53) (-1)
  · change directData.holoMaps[82]!.pairNumbers[7]! = 2011
    rw [holo_numbers_code082]
    decide
  · exact row_decode_of_list_query directData 2011 (sortPair 44 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 53) 3 0 1 5 82
      masks044 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[82]!.signs[7]! = (-1)
    rw [holo_signs_code082]
    decide
  · exact Or.inr rfl

theorem holo_row_code082_index008 :
    HoloNaturalRow directData (82 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 82 8 1989 (sortPair 43 54) (-1)
  · change directData.holoMaps[82]!.pairNumbers[8]! = 1989
    rw [holo_numbers_code082]
    decide
  · exact row_decode_of_list_query directData 1989 (sortPair 43 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 54) 1 4 3 1 82
      masks043 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[82]!.signs[8]! = (-1)
    rw [holo_signs_code082]
    decide
  · exact Or.inr rfl

theorem holo_rows_code082 :
    ∀ i : Fin ((holoCoordinates directData).gram 82).dimension,
      HoloRowSound directData (82 : Fin 256) i := by
  apply holo_rows_of_natural directData 82 9 holo_dimension_code082
  intro j
  fin_cases j
  · exact holo_row_code082_index000
  · exact holo_row_code082_index001
  · exact holo_row_code082_index002
  · exact holo_row_code082_index003
  · exact holo_row_code082_index004
  · exact holo_row_code082_index005
  · exact holo_row_code082_index006
  · exact holo_row_code082_index007
  · exact holo_row_code082_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
