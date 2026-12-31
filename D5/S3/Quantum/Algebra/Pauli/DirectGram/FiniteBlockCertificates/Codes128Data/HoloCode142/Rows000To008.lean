/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode142/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code142 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode142/Rows000To008.holo_rows_code142
   digest: Exact holo_rows_code142 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code142Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code142_index000 :
    HoloNaturalRow directData (142 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 142 0 151 (sortPair 2 20) 1
  · change directData.holoMaps[142]!.pairNumbers[0]! = 151
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 151 (sortPair 2 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 20) 8 8 6 0 142
      masks002 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[0]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_row_code142_index001 :
    HoloNaturalRow directData (142 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 142 1 276 (sortPair 4 18) 1
  · change directData.holoMaps[142]!.pairNumbers[1]! = 276
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 276 (sortPair 4 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 18) 4 0 10 8 142
      masks004 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[1]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_row_code142_index002 :
    HoloNaturalRow directData (142 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 142 2 397 (sortPair 6 16) 1
  · change directData.holoMaps[142]!.pairNumbers[2]! = 397
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 397 (sortPair 6 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 16) 12 8 2 0 142
      masks006 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[2]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_row_code142_index003 :
    HoloNaturalRow directData (142 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 142 3 339 (sortPair 5 19) (-1)
  · change directData.holoMaps[142]!.pairNumbers[3]! = 339
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 339 (sortPair 5 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 19) 12 0 2 8 142
      masks005 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[3]! = (-1)
    rw [holo_signs_code142]
    decide
  · exact Or.inr rfl

theorem holo_row_code142_index004 :
    HoloNaturalRow directData (142 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 142 4 458 (sortPair 7 17) (-1)
  · change directData.holoMaps[142]!.pairNumbers[4]! = 458
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 458 (sortPair 7 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 17) 4 8 10 0 142
      masks007 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[4]! = (-1)
    rw [holo_signs_code142]
    decide
  · exact Or.inr rfl

theorem holo_row_code142_index005 :
    HoloNaturalRow directData (142 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 142 5 637 (sortPair 10 22) 1
  · change directData.holoMaps[142]!.pairNumbers[5]! = 637
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 637 (sortPair 10 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 22) 12 12 2 4 142
      masks010 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[5]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_row_code142_index006 :
    HoloNaturalRow directData (142 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 142 6 854 (sortPair 14 21) 1
  · change directData.holoMaps[142]!.pairNumbers[6]! = 854
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 854 (sortPair 14 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 21) 8 12 6 4 142
      masks014 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[6]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_row_code142_index007 :
    HoloNaturalRow directData (142 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 142 7 1384 (sortPair 25 34) 1
  · change directData.holoMaps[142]!.pairNumbers[7]! = 1384
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 1384 (sortPair 25 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 34) 10 10 4 2 142
      masks025 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[7]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_row_code142_index008 :
    HoloNaturalRow directData (142 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 142 8 1463 (sortPair 27 32) 1
  · change directData.holoMaps[142]!.pairNumbers[8]! = 1463
    rw [holo_numbers_code142]
    decide
  · exact row_decode_of_list_query directData 1463 (sortPair 27 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 32) 6 2 8 10 142
      masks027 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[142]!.signs[8]! = 1
    rw [holo_signs_code142]
    decide
  · exact Or.inl rfl

theorem holo_rows_code142 :
    ∀ i : Fin ((holoCoordinates directData).gram 142).dimension,
      HoloRowSound directData (142 : Fin 256) i := by
  apply holo_rows_of_natural directData 142 9 holo_dimension_code142
  intro j
  fin_cases j
  · exact holo_row_code142_index000
  · exact holo_row_code142_index001
  · exact holo_row_code142_index002
  · exact holo_row_code142_index003
  · exact holo_row_code142_index004
  · exact holo_row_code142_index005
  · exact holo_row_code142_index006
  · exact holo_row_code142_index007
  · exact holo_row_code142_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
