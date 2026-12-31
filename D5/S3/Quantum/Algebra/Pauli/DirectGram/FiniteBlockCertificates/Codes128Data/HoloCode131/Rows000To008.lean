/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode131/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code131 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode131/Rows000To008.holo_rows_code131
   digest: Exact holo_rows_code131 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code131Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code131_index000 :
    HoloNaturalRow directData (131 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 131 0 239 (sortPair 3 44) 1
  · change directData.holoMaps[131]!.pairNumbers[0]! = 239
    rw [holo_numbers_code131]
    decide
  · exact row_decode_of_list_query directData 239 (sortPair 3 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 44) 0 8 3 0 131
      masks003 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[131]!.signs[0]! = 1
    rw [holo_signs_code131]
    decide
  · exact Or.inl rfl

theorem holo_row_code131_index001 :
    HoloNaturalRow directData (131 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 131 1 976 (sortPair 16 40) 1
  · change directData.holoMaps[131]!.pairNumbers[1]! = 976
    rw [holo_numbers_code131]
    decide
  · exact row_decode_of_list_query directData 976 (sortPair 16 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 40) 2 0 1 8 131
      masks016 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[131]!.signs[1]! = 1
    rw [holo_signs_code131]
    decide
  · exact Or.inl rfl

theorem holo_row_code131_index002 :
    HoloNaturalRow directData (131 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 131 2 1120 (sortPair 19 37) 1
  · change directData.holoMaps[131]!.pairNumbers[2]! = 1120
    rw [holo_numbers_code131]
    decide
  · exact row_decode_of_list_query directData 1120 (sortPair 19 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 37) 2 8 1 0 131
      masks019 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[131]!.signs[2]! = 1
    rw [holo_signs_code131]
    decide
  · exact Or.inl rfl

theorem holo_row_code131_index003 :
    HoloNaturalRow directData (131 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 131 3 1073 (sortPair 18 38) (-1)
  · change directData.holoMaps[131]!.pairNumbers[3]! = 1073
    rw [holo_numbers_code131]
    decide
  · exact row_decode_of_list_query directData 1073 (sortPair 18 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 38) 10 8 9 0 131
      masks018 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[131]!.signs[3]! = (-1)
    rw [holo_signs_code131]
    decide
  · exact Or.inr rfl

theorem holo_row_code131_index004 :
    HoloNaturalRow directData (131 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 131 4 1025 (sortPair 17 39) (-1)
  · change directData.holoMaps[131]!.pairNumbers[4]! = 1025
    rw [holo_numbers_code131]
    decide
  · exact row_decode_of_list_query directData 1025 (sortPair 17 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 39) 10 0 9 8 131
      masks017 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[131]!.signs[4]! = (-1)
    rw [holo_signs_code131]
    decide
  · exact Or.inr rfl

theorem holo_row_code131_index005 :
    HoloNaturalRow directData (131 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 131 5 1437 (sortPair 26 46) 1
  · change directData.holoMaps[131]!.pairNumbers[5]! = 1437
    rw [holo_numbers_code131]
    decide
  · exact row_decode_of_list_query directData 1437 (sortPair 26 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 46) 2 10 1 2 131
      masks026 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[131]!.signs[5]! = 1
    rw [holo_signs_code131]
    decide
  · exact Or.inl rfl

theorem holo_row_code131_index006 :
    HoloNaturalRow directData (131 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 131 6 1695 (sortPair 33 45) 1
  · change directData.holoMaps[131]!.pairNumbers[6]! = 1695
    rw [holo_numbers_code131]
    decide
  · exact row_decode_of_list_query directData 1695 (sortPair 33 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 45) 0 10 3 2 131
      masks033 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[131]!.signs[6]! = 1
    rw [holo_signs_code131]
    decide
  · exact Or.inl rfl

theorem holo_row_code131_index007 :
    HoloNaturalRow directData (131 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 131 7 2139 (sortPair 50 64) 1
  · change directData.holoMaps[131]!.pairNumbers[7]! = 2139
    rw [holo_numbers_code131]
    decide
  · exact row_decode_of_list_query directData 2139 (sortPair 50 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 64) 1 9 2 1 131
      masks050 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[131]!.signs[7]! = 1
    rw [holo_signs_code131]
    decide
  · exact Or.inl rfl

theorem holo_row_code131_index008 :
    HoloNaturalRow directData (131 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 131 8 2193 (sortPair 54 60) 1
  · change directData.holoMaps[131]!.pairNumbers[8]! = 2193
    rw [holo_numbers_code131]
    decide
  · exact row_decode_of_list_query directData 2193 (sortPair 54 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 60) 3 1 0 9 131
      masks054 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[131]!.signs[8]! = 1
    rw [holo_signs_code131]
    decide
  · exact Or.inl rfl

theorem holo_rows_code131 :
    ∀ i : Fin ((holoCoordinates directData).gram 131).dimension,
      HoloRowSound directData (131 : Fin 256) i := by
  apply holo_rows_of_natural directData 131 9 holo_dimension_code131
  intro j
  fin_cases j
  · exact holo_row_code131_index000
  · exact holo_row_code131_index001
  · exact holo_row_code131_index002
  · exact holo_row_code131_index003
  · exact holo_row_code131_index004
  · exact holo_row_code131_index005
  · exact holo_row_code131_index006
  · exact holo_row_code131_index007
  · exact holo_row_code131_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
