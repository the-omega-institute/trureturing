/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode071/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code071 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/HoloCode071/Rows000To008.holo_rows_code071
   digest: Exact holo_rows_code071 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.Code071Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code071_index000 :
    HoloNaturalRow directData (71 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 71 0 544 (sortPair 8 44) 1
  · change directData.holoMaps[71]!.pairNumbers[0]! = 544
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 544 (sortPair 8 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 44) 4 4 3 0 71
      masks008 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[0]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_row_code071_index001 :
    HoloNaturalRow directData (71 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 71 1 978 (sortPair 16 42) 1
  · change directData.holoMaps[71]!.pairNumbers[1]! = 978
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 978 (sortPair 16 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 42) 2 0 5 4 71
      masks016 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[1]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_row_code071_index002 :
    HoloNaturalRow directData (71 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 71 2 1213 (sortPair 21 37) 1
  · change directData.holoMaps[71]!.pairNumbers[2]! = 1213
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 1213 (sortPair 21 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 37) 6 4 1 0 71
      masks021 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[2]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_row_code071_index003 :
    HoloNaturalRow directData (71 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 71 3 1173 (sortPair 20 43) (-1)
  · change directData.holoMaps[71]!.pairNumbers[3]! = 1173
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 1173 (sortPair 20 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 43) 6 0 1 4 71
      masks020 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[3]! = (-1)
    rw [holo_signs_code071]
    decide
  · exact Or.inr rfl

theorem holo_row_code071_index004 :
    HoloNaturalRow directData (71 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 71 4 1262 (sortPair 22 41) (-1)
  · change directData.holoMaps[71]!.pairNumbers[4]! = 1262
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 1262 (sortPair 22 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 41) 2 4 5 0 71
      masks022 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[4]! = (-1)
    rw [holo_signs_code071]
    decide
  · exact Or.inr rfl

theorem holo_row_code071_index005 :
    HoloNaturalRow directData (71 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 71 5 1516 (sortPair 28 46) 1
  · change directData.holoMaps[71]!.pairNumbers[5]! = 1516
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 1516 (sortPair 28 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 46) 6 6 1 2 71
      masks028 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[5]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_row_code071_index006 :
    HoloNaturalRow directData (71 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 71 6 1760 (sortPair 35 45) 1
  · change directData.holoMaps[71]!.pairNumbers[6]! = 1760
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 1760 (sortPair 35 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 45) 4 6 3 2 71
      masks035 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[6]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_row_code071_index007 :
    HoloNaturalRow directData (71 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 71 7 2170 (sortPair 52 64) 1
  · change directData.holoMaps[71]!.pairNumbers[7]! = 2170
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 2170 (sortPair 52 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 64) 5 5 2 1 71
      masks052 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[7]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_row_code071_index008 :
    HoloNaturalRow directData (71 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 71 8 2195 (sortPair 54 62) 1
  · change directData.holoMaps[71]!.pairNumbers[8]! = 2195
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 2195 (sortPair 54 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 62) 3 1 4 5 71
      masks054 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[8]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_rows_code071 :
    ∀ i : Fin ((holoCoordinates directData).gram 71).dimension,
      HoloRowSound directData (71 : Fin 256) i := by
  apply holo_rows_of_natural directData 71 9 holo_dimension_code071
  intro j
  fin_cases j
  · exact holo_row_code071_index000
  · exact holo_row_code071_index001
  · exact holo_row_code071_index002
  · exact holo_row_code071_index003
  · exact holo_row_code071_index004
  · exact holo_row_code071_index005
  · exact holo_row_code071_index006
  · exact holo_row_code071_index007
  · exact holo_row_code071_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
