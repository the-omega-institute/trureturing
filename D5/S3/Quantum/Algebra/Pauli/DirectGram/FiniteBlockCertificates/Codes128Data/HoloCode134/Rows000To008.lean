/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode134/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code134 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode134/Rows000To008.holo_rows_code134
   digest: Exact holo_rows_code134 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code134Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code134_index000 :
    HoloNaturalRow directData (134 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 134 0 215 (sortPair 3 20) 1
  · change directData.holoMaps[134]!.pairNumbers[0]! = 215
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 215 (sortPair 3 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 20) 0 8 6 0 134
      masks003 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[0]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_row_code134_index001 :
    HoloNaturalRow directData (134 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 134 1 277 (sortPair 4 19) 1
  · change directData.holoMaps[134]!.pairNumbers[1]! = 277
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 277 (sortPair 4 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 19) 4 0 2 8 134
      masks004 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[1]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_row_code134_index002 :
    HoloNaturalRow directData (134 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 134 2 457 (sortPair 7 16) 1
  · change directData.holoMaps[134]!.pairNumbers[2]! = 457
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 457 (sortPair 7 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 16) 4 8 2 0 134
      masks007 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[2]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_row_code134_index003 :
    HoloNaturalRow directData (134 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 134 3 398 (sortPair 6 17) (-1)
  · change directData.holoMaps[134]!.pairNumbers[3]! = 398
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 398 (sortPair 6 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 17) 12 8 10 0 134
      masks006 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[3]! = (-1)
    rw [holo_signs_code134]
    decide
  · exact Or.inr rfl

theorem holo_row_code134_index004 :
    HoloNaturalRow directData (134 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 134 4 338 (sortPair 5 18) (-1)
  · change directData.holoMaps[134]!.pairNumbers[4]! = 338
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 338 (sortPair 5 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 18) 12 0 10 8 134
      masks005 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[4]! = (-1)
    rw [holo_signs_code134]
    decide
  · exact Or.inr rfl

theorem holo_row_code134_index005 :
    HoloNaturalRow directData (134 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 134 5 693 (sortPair 11 22) 1
  · change directData.holoMaps[134]!.pairNumbers[5]! = 693
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 693 (sortPair 11 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 22) 4 12 2 4 134
      masks011 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[5]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_row_code134_index006 :
    HoloNaturalRow directData (134 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 134 6 906 (sortPair 15 21) 1
  · change directData.holoMaps[134]!.pairNumbers[6]! = 906
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 906 (sortPair 15 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 21) 0 12 6 4 134
      masks015 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[6]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_row_code134_index007 :
    HoloNaturalRow directData (134 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 134 7 1425 (sortPair 26 34) 1
  · change directData.holoMaps[134]!.pairNumbers[7]! = 1425
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 1425 (sortPair 26 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 34) 2 10 4 2 134
      masks026 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[7]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_row_code134_index008 :
    HoloNaturalRow directData (134 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 134 8 1464 (sortPair 27 33) 1
  · change directData.holoMaps[134]!.pairNumbers[8]! = 1464
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 1464 (sortPair 27 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 33) 6 2 0 10 134
      masks027 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[8]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_rows_code134 :
    ∀ i : Fin ((holoCoordinates directData).gram 134).dimension,
      HoloRowSound directData (134 : Fin 256) i := by
  apply holo_rows_of_natural directData 134 9 holo_dimension_code134
  intro j
  fin_cases j
  · exact holo_row_code134_index000
  · exact holo_row_code134_index001
  · exact holo_row_code134_index002
  · exact holo_row_code134_index003
  · exact holo_row_code134_index004
  · exact holo_row_code134_index005
  · exact holo_row_code134_index006
  · exact holo_row_code134_index007
  · exact holo_row_code134_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
