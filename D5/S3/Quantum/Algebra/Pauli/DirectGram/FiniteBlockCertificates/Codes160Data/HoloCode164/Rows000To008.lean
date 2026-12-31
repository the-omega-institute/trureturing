/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode164/Rows000To008
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code164 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode164/Rows000To008.holo_rows_code164
   digest: Exact holo_rows_code164 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code164Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code164_index000 :
    HoloNaturalRow directData (164 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 164 0 229 (sortPair 3 34) 1
  · change directData.holoMaps[164]!.pairNumbers[0]! = 229
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 229 (sortPair 3 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 34) 0 8 4 2 164
      masks003 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[0]! = 1
    rw [holo_signs_code164]
    decide
  · exact Or.inl rfl

theorem holo_row_code164_index001 :
    HoloNaturalRow directData (164 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 164 1 291 (sortPair 4 33) 1
  · change directData.holoMaps[164]!.pairNumbers[1]! = 291
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 291 (sortPair 4 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 33) 4 0 0 10 164
      masks004 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[1]! = 1
    rw [holo_signs_code164]
    decide
  · exact Or.inl rfl

theorem holo_row_code164_index002 :
    HoloNaturalRow directData (164 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 164 2 471 (sortPair 7 30) 1
  · change directData.holoMaps[164]!.pairNumbers[2]! = 471
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 471 (sortPair 7 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 30) 4 8 0 2 164
      masks007 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[2]! = 1
    rw [holo_signs_code164]
    decide
  · exact Or.inl rfl

theorem holo_row_code164_index003 :
    HoloNaturalRow directData (164 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 164 3 412 (sortPair 6 31) (-1)
  · change directData.holoMaps[164]!.pairNumbers[3]! = 412
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 412 (sortPair 6 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 31) 12 8 8 2 164
      masks006 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[3]! = (-1)
    rw [holo_signs_code164]
    decide
  · exact Or.inr rfl

theorem holo_row_code164_index004 :
    HoloNaturalRow directData (164 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 164 4 352 (sortPair 5 32) (-1)
  · change directData.holoMaps[164]!.pairNumbers[4]! = 352
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 352 (sortPair 5 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 32) 12 0 8 10 164
      masks005 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[4]! = (-1)
    rw [holo_signs_code164]
    decide
  · exact Or.inr rfl

theorem holo_row_code164_index005 :
    HoloNaturalRow directData (164 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 164 5 707 (sortPair 11 36) 1
  · change directData.holoMaps[164]!.pairNumbers[5]! = 707
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 707 (sortPair 11 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 36) 4 12 0 6 164
      masks011 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[5]! = 1
    rw [holo_signs_code164]
    decide
  · exact Or.inl rfl

theorem holo_row_code164_index006 :
    HoloNaturalRow directData (164 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 164 6 920 (sortPair 15 35) 1
  · change directData.holoMaps[164]!.pairNumbers[6]! = 920
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 920 (sortPair 15 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 35) 0 12 4 6 164
      masks015 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[6]! = 1
    rw [holo_signs_code164]
    decide
  · exact Or.inl rfl

theorem holo_row_code164_index007 :
    HoloNaturalRow directData (164 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 164 7 1156 (sortPair 20 26) (-1)
  · change directData.holoMaps[164]!.pairNumbers[7]! = 1156
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 1156 (sortPair 20 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 26) 6 0 2 10 164
      masks020 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[7]! = (-1)
    rw [holo_signs_code164]
    decide
  · exact Or.inr rfl

theorem holo_row_code164_index008 :
    HoloNaturalRow directData (164 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 164 8 1110 (sortPair 19 27) (-1)
  · change directData.holoMaps[164]!.pairNumbers[8]! = 1110
    rw [holo_numbers_code164]
    decide
  · exact row_decode_of_list_query directData 1110 (sortPair 19 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 27) 2 8 6 2 164
      masks019 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[164]!.signs[8]! = (-1)
    rw [holo_signs_code164]
    decide
  · exact Or.inr rfl

theorem holo_rows_code164 :
    ∀ i : Fin ((holoCoordinates directData).gram 164).dimension,
      HoloRowSound directData (164 : Fin 256) i := by
  apply holo_rows_of_natural directData 164 9 holo_dimension_code164
  intro j
  fin_cases j
  · exact holo_row_code164_index000
  · exact holo_row_code164_index001
  · exact holo_row_code164_index002
  · exact holo_row_code164_index003
  · exact holo_row_code164_index004
  · exact holo_row_code164_index005
  · exact holo_row_code164_index006
  · exact holo_row_code164_index007
  · exact holo_row_code164_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
