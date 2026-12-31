/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode169/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code169 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode169/Rows000To008.holo_rows_code169
   digest: Exact holo_rows_code169 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code169Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code169_index000 :
    HoloNaturalRow directData (169 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 169 0 177 (sortPair 2 46) 1
  · change directData.holoMaps[169]!.pairNumbers[0]! = 177
    rw [holo_numbers_code169]
    decide
  · exact row_decode_of_list_query directData 177 (sortPair 2 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 46) 8 8 1 2 169
      masks002 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[169]!.signs[0]! = 1
    rw [holo_signs_code169]
    decide
  · exact Or.inl rfl

theorem holo_row_code169_index001 :
    HoloNaturalRow directData (169 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 169 1 1584 (sortPair 30 39) 1
  · change directData.holoMaps[169]!.pairNumbers[1]! = 1584
    rw [holo_numbers_code169]
    decide
  · exact row_decode_of_list_query directData 1584 (sortPair 30 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 39) 0 2 9 8 169
      masks030 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[169]!.signs[1]! = 1
    rw [holo_signs_code169]
    decide
  · exact Or.inl rfl

theorem holo_row_code169_index002 :
    HoloNaturalRow directData (169 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 169 2 1653 (sortPair 32 37) 1
  · change directData.holoMaps[169]!.pairNumbers[2]! = 1653
    rw [holo_numbers_code169]
    decide
  · exact row_decode_of_list_query directData 1653 (sortPair 32 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 37) 8 10 1 0 169
      masks032 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[169]!.signs[2]! = 1
    rw [holo_signs_code169]
    decide
  · exact Or.inl rfl

theorem holo_row_code169_index003 :
    HoloNaturalRow directData (169 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 169 3 1621 (sortPair 31 40) (-1)
  · change directData.holoMaps[169]!.pairNumbers[3]! = 1621
    rw [holo_numbers_code169]
    decide
  · exact row_decode_of_list_query directData 1621 (sortPair 31 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 40) 8 2 1 8 169
      masks031 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[169]!.signs[3]! = (-1)
    rw [holo_signs_code169]
    decide
  · exact Or.inr rfl

theorem holo_row_code169_index004 :
    HoloNaturalRow directData (169 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 169 4 1688 (sortPair 33 38) (-1)
  · change directData.holoMaps[169]!.pairNumbers[4]! = 1688
    rw [holo_numbers_code169]
    decide
  · exact row_decode_of_list_query directData 1688 (sortPair 33 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 38) 0 10 9 0 169
      masks033 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[169]!.signs[4]! = (-1)
    rw [holo_signs_code169]
    decide
  · exact Or.inr rfl

theorem holo_row_code169_index005 :
    HoloNaturalRow directData (169 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 169 5 1394 (sortPair 25 44) (-1)
  · change directData.holoMaps[169]!.pairNumbers[5]! = 1394
    rw [holo_numbers_code169]
    decide
  · exact row_decode_of_list_query directData 1394 (sortPair 25 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 44) 10 10 3 0 169
      masks025 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[169]!.signs[5]! = (-1)
    rw [holo_signs_code169]
    decide
  · exact Or.inr rfl

theorem holo_row_code169_index006 :
    HoloNaturalRow directData (169 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 169 6 1080 (sortPair 18 45) (-1)
  · change directData.holoMaps[169]!.pairNumbers[6]! = 1080
    rw [holo_numbers_code169]
    decide
  · exact row_decode_of_list_query directData 1080 (sortPair 18 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 45) 10 8 3 2 169
      masks018 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[169]!.signs[6]! = (-1)
    rw [holo_signs_code169]
    decide
  · exact Or.inr rfl

theorem holo_row_code169_index007 :
    HoloNaturalRow directData (169 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 169 7 2124 (sortPair 49 66) 1
  · change directData.holoMaps[169]!.pairNumbers[7]! = 2124
    rw [holo_numbers_code169]
    decide
  · exact row_decode_of_list_query directData 2124 (sortPair 49 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 66) 9 9 0 3 169
      masks049 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[169]!.signs[7]! = 1
    rw [holo_signs_code169]
    decide
  · exact Or.inl rfl

theorem holo_row_code169_index008 :
    HoloNaturalRow directData (169 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 169 8 2215 (sortPair 56 59) 1
  · change directData.holoMaps[169]!.pairNumbers[8]! = 2215
    rw [holo_numbers_code169]
    decide
  · exact row_decode_of_list_query directData 2215 (sortPair 56 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 59) 1 3 8 9 169
      masks056 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[169]!.signs[8]! = 1
    rw [holo_signs_code169]
    decide
  · exact Or.inl rfl

theorem holo_rows_code169 :
    ∀ i : Fin ((holoCoordinates directData).gram 169).dimension,
      HoloRowSound directData (169 : Fin 256) i := by
  apply holo_rows_of_natural directData 169 9 holo_dimension_code169
  intro j
  fin_cases j
  · exact holo_row_code169_index000
  · exact holo_row_code169_index001
  · exact holo_row_code169_index002
  · exact holo_row_code169_index003
  · exact holo_row_code169_index004
  · exact holo_row_code169_index005
  · exact holo_row_code169_index006
  · exact holo_row_code169_index007
  · exact holo_row_code169_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
