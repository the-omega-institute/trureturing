/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode140/Rows000To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code140 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode140/Rows000To013.holo_rows_code140
   digest: Exact holo_rows_code140 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code140Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code140_index000 :
    HoloNaturalRow directData (140 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 140 0 6 (sortPair 0 6) 1
  · change directData.holoMaps[140]!.pairNumbers[0]! = 6
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 6 (sortPair 0 6) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 6) 0 0 12 8 140
      masks000 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[0]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index001 :
    HoloNaturalRow directData (140 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 140 1 135 (sortPair 2 4) 1
  · change directData.holoMaps[140]!.pairNumbers[1]! = 135
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 135 (sortPair 2 4) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 4) 8 8 4 0 140
      masks002 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[1]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index002 :
    HoloNaturalRow directData (140 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 140 2 1055 (sortPair 18 20) 1
  · change directData.holoMaps[140]!.pairNumbers[2]! = 1055
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 1055 (sortPair 18 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 20) 10 8 6 0 140
      masks018 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[2]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index003 :
    HoloNaturalRow directData (140 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 140 3 1377 (sortPair 25 27) 1
  · change directData.holoMaps[140]!.pairNumbers[3]! = 1377
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 1377 (sortPair 25 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 27) 10 10 6 2 140
      masks025 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[3]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index004 :
    HoloNaturalRow directData (140 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 140 4 1650 (sortPair 32 34) 1
  · change directData.holoMaps[140]!.pairNumbers[4]! = 1650
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 1650 (sortPair 32 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 34) 8 10 4 2 140
      masks032 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[4]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index005 :
    HoloNaturalRow directData (140 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 140 5 1874 (sortPair 39 41) 1
  · change directData.holoMaps[140]!.pairNumbers[5]! = 1874
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 1874 (sortPair 39 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 41) 9 8 5 0 140
      masks039 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[5]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index006 :
    HoloNaturalRow directData (140 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 140 6 2109 (sortPair 49 51) 1
  · change directData.holoMaps[140]!.pairNumbers[6]! = 2109
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 2109 (sortPair 49 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 51) 9 9 5 1 140
      masks049 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[6]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index007 :
    HoloNaturalRow directData (140 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 140 7 2244 (sortPair 59 61) 1
  · change directData.holoMaps[140]!.pairNumbers[7]! = 2244
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 2244 (sortPair 59 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 59 61) 8 9 4 1 140
      masks059 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[7]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index008 :
    HoloNaturalRow directData (140 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 140 8 73 (sortPair 1 7) (-1)
  · change directData.holoMaps[140]!.pairNumbers[8]! = 73
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 73 (sortPair 1 7) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 7) 8 0 4 8 140
      masks001 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[8]! = (-1)
    rw [holo_signs_code140]
    decide
  · exact Or.inr rfl

theorem holo_row_code140_index009 :
    HoloNaturalRow directData (140 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 140 9 200 (sortPair 3 5) (-1)
  · change directData.holoMaps[140]!.pairNumbers[9]! = 200
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 200 (sortPair 3 5) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 5) 0 8 12 0 140
      masks003 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[9]! = (-1)
    rw [holo_signs_code140]
    decide
  · exact Or.inr rfl

theorem holo_row_code140_index010 :
    HoloNaturalRow directData (140 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 140 10 514 (sortPair 8 14) 1
  · change directData.holoMaps[140]!.pairNumbers[10]! = 514
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 514 (sortPair 8 14) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 14) 4 4 8 12 140
      masks008 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[10]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index011 :
    HoloNaturalRow directData (140 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 140 11 627 (sortPair 10 12) 1
  · change directData.holoMaps[140]!.pairNumbers[11]! = 627
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 627 (sortPair 10 12) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 12) 12 12 0 4 140
      masks010 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[11]! = 1
    rw [holo_signs_code140]
    decide
  · exact Or.inl rfl

theorem holo_row_code140_index012 :
    HoloNaturalRow directData (140 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 140 12 573 (sortPair 9 15) (-1)
  · change directData.holoMaps[140]!.pairNumbers[12]! = 573
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 573 (sortPair 9 15) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 15) 12 4 0 12 140
      masks009 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[12]! = (-1)
    rw [holo_signs_code140]
    decide
  · exact Or.inr rfl

theorem holo_row_code140_index013 :
    HoloNaturalRow directData (140 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 140 13 684 (sortPair 11 13) (-1)
  · change directData.holoMaps[140]!.pairNumbers[13]! = 684
    rw [holo_numbers_code140]
    decide
  · exact row_decode_of_list_query directData 684 (sortPair 11 13) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 13) 4 12 8 4 140
      masks011 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[140]!.signs[13]! = (-1)
    rw [holo_signs_code140]
    decide
  · exact Or.inr rfl

theorem holo_rows_code140 :
    ∀ i : Fin ((holoCoordinates directData).gram 140).dimension,
      HoloRowSound directData (140 : Fin 256) i := by
  apply holo_rows_of_natural directData 140 14 holo_dimension_code140
  intro j
  fin_cases j
  · exact holo_row_code140_index000
  · exact holo_row_code140_index001
  · exact holo_row_code140_index002
  · exact holo_row_code140_index003
  · exact holo_row_code140_index004
  · exact holo_row_code140_index005
  · exact holo_row_code140_index006
  · exact holo_row_code140_index007
  · exact holo_row_code140_index008
  · exact holo_row_code140_index009
  · exact holo_row_code140_index010
  · exact holo_row_code140_index011
  · exact holo_row_code140_index012
  · exact holo_row_code140_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
