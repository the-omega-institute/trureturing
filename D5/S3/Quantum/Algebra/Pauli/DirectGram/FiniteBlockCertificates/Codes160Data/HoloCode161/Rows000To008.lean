/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode161/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code161 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode161/Rows000To008.holo_rows_code161
   digest: Exact holo_rows_code161 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code161Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code161_index000 :
    HoloNaturalRow directData (161 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 161 0 241 (sortPair 3 46) 1
  · change directData.holoMaps[161]!.pairNumbers[0]! = 241
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 241 (sortPair 3 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 46) 0 8 1 2 161
      masks003 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[0]! = 1
    rw [holo_signs_code161]
    decide
  · exact Or.inl rfl

theorem holo_row_code161_index001 :
    HoloNaturalRow directData (161 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 161 1 1585 (sortPair 30 40) 1
  · change directData.holoMaps[161]!.pairNumbers[1]! = 1585
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 1585 (sortPair 30 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 40) 0 2 1 8 161
      masks030 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[1]! = 1
    rw [holo_signs_code161]
    decide
  · exact Or.inl rfl

theorem holo_row_code161_index002 :
    HoloNaturalRow directData (161 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 161 2 1687 (sortPair 33 37) 1
  · change directData.holoMaps[161]!.pairNumbers[2]! = 1687
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 1687 (sortPair 33 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 37) 0 10 1 0 161
      masks033 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[2]! = 1
    rw [holo_signs_code161]
    decide
  · exact Or.inl rfl

theorem holo_row_code161_index003 :
    HoloNaturalRow directData (161 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 161 3 1654 (sortPair 32 38) (-1)
  · change directData.holoMaps[161]!.pairNumbers[3]! = 1654
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 1654 (sortPair 32 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 38) 8 10 9 0 161
      masks032 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[3]! = (-1)
    rw [holo_signs_code161]
    decide
  · exact Or.inr rfl

theorem holo_row_code161_index004 :
    HoloNaturalRow directData (161 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 161 4 1620 (sortPair 31 39) (-1)
  · change directData.holoMaps[161]!.pairNumbers[4]! = 1620
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 1620 (sortPair 31 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 39) 8 2 9 8 161
      masks031 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[4]! = (-1)
    rw [holo_signs_code161]
    decide
  · exact Or.inr rfl

theorem holo_row_code161_index005 :
    HoloNaturalRow directData (161 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 161 5 1435 (sortPair 26 44) (-1)
  · change directData.holoMaps[161]!.pairNumbers[5]! = 1435
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 1435 (sortPair 26 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 44) 2 10 3 0 161
      masks026 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[5]! = (-1)
    rw [holo_signs_code161]
    decide
  · exact Or.inr rfl

theorem holo_row_code161_index006 :
    HoloNaturalRow directData (161 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 161 6 1128 (sortPair 19 45) (-1)
  · change directData.holoMaps[161]!.pairNumbers[6]! = 1128
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 1128 (sortPair 19 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 45) 2 8 3 2 161
      masks019 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[6]! = (-1)
    rw [holo_signs_code161]
    decide
  · exact Or.inr rfl

theorem holo_row_code161_index007 :
    HoloNaturalRow directData (161 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 161 7 2141 (sortPair 50 66) 1
  · change directData.holoMaps[161]!.pairNumbers[7]! = 2141
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 2141 (sortPair 50 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 66) 1 9 0 3 161
      masks050 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[7]! = 1
    rw [holo_signs_code161]
    decide
  · exact Or.inl rfl

theorem holo_row_code161_index008 :
    HoloNaturalRow directData (161 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 161 8 2216 (sortPair 56 60) 1
  · change directData.holoMaps[161]!.pairNumbers[8]! = 2216
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 2216 (sortPair 56 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 60) 1 3 0 9 161
      masks056 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[8]! = 1
    rw [holo_signs_code161]
    decide
  · exact Or.inl rfl

theorem holo_rows_code161 :
    ∀ i : Fin ((holoCoordinates directData).gram 161).dimension,
      HoloRowSound directData (161 : Fin 256) i := by
  apply holo_rows_of_natural directData 161 9 holo_dimension_code161
  intro j
  fin_cases j
  · exact holo_row_code161_index000
  · exact holo_row_code161_index001
  · exact holo_row_code161_index002
  · exact holo_row_code161_index003
  · exact holo_row_code161_index004
  · exact holo_row_code161_index005
  · exact holo_row_code161_index006
  · exact holo_row_code161_index007
  · exact holo_row_code161_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
