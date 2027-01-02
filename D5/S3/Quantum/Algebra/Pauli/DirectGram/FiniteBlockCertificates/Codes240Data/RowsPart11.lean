/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart11
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart11.holo_row_code251_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code251_index000 :
    HoloNaturalRow directData (251 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 251 0 888 (sortPair 14 55) 1
  · change directData.holoMaps[251]!.pairNumbers[0]! = 888
    rw [holo_numbers_code251]
    decide
  · exact row_decode_of_list_query directData 888 (sortPair 14 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 55) 8 12 3 3 251
      masks014 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[251]!.signs[0]! = 1
    rw [holo_signs_code251]
    decide
  · exact Or.inl rfl

theorem holo_row_code251_index001 :
    HoloNaturalRow directData (251 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 251 1 1403 (sortPair 25 53) 1
  · change directData.holoMaps[251]!.pairNumbers[1]! = 1403
    rw [holo_numbers_code251]
    decide
  · exact row_decode_of_list_query directData 1403 (sortPair 25 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 53) 10 10 1 5 251
      masks025 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[251]!.signs[1]! = 1
    rw [holo_signs_code251]
    decide
  · exact Or.inl rfl

theorem holo_row_code251_index002 :
    HoloNaturalRow directData (251 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 251 2 1557 (sortPair 29 49) 1
  · change directData.holoMaps[251]!.pairNumbers[2]! = 1557
    rw [holo_numbers_code251]
    decide
  · exact row_decode_of_list_query directData 1557 (sortPair 29 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 49) 2 6 9 9 251
      masks029 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[251]!.signs[2]! = 1
    rw [holo_signs_code251]
    decide
  · exact Or.inl rfl

theorem holo_rows_code251 :
    ∀ i : Fin ((holoCoordinates directData).gram 251).dimension,
      HoloRowSound directData (251 : Fin 256) i := by
  apply holo_rows_of_natural directData 251 3 holo_dimension_code251
  intro j
  fin_cases j
  · exact holo_row_code251_index000
  · exact holo_row_code251_index001
  · exact holo_row_code251_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code251_index000 :
    MixedNaturalRow directData (251 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 251 0 993 (14,55) 1
  · change directData.mixedMaps[251]!.pairNumbers[0]! = 993
    rw [mixed_numbers_code251]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,55) 8 12 3 3 251
      masks014 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[251]!.signs[0]! = 1
    rw [mixed_signs_code251]
    decide
  · exact Or.inl rfl

theorem mixed_row_code251_index001 :
    MixedNaturalRow directData (251 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 251 1 1728 (25,53) 1
  · change directData.mixedMaps[251]!.pairNumbers[1]! = 1728
    rw [mixed_numbers_code251]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,53) 10 10 1 5 251
      masks025 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[251]!.signs[1]! = 1
    rw [mixed_signs_code251]
    decide
  · exact Or.inl rfl

theorem mixed_row_code251_index002 :
    MixedNaturalRow directData (251 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 251 2 1992 (29,49) 1
  · change directData.mixedMaps[251]!.pairNumbers[2]! = 1992
    rw [mixed_numbers_code251]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,49) 2 6 9 9 251
      masks029 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[251]!.signs[2]! = 1
    rw [mixed_signs_code251]
    decide
  · exact Or.inl rfl

theorem mixed_row_code251_index003 :
    MixedNaturalRow directData (251 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 251 3 3312 (49,29) 1
  · change directData.mixedMaps[251]!.pairNumbers[3]! = 3312
    rw [mixed_numbers_code251]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,29) 9 9 2 6 251
      masks049 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[251]!.signs[3]! = 1
    rw [mixed_signs_code251]
    decide
  · exact Or.inl rfl

theorem mixed_row_code251_index004 :
    MixedNaturalRow directData (251 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 251 4 3576 (53,25) 1
  · change directData.mixedMaps[251]!.pairNumbers[4]! = 3576
    rw [mixed_numbers_code251]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,25) 1 5 10 10 251
      masks053 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[251]!.signs[4]! = 1
    rw [mixed_signs_code251]
    decide
  · exact Or.inl rfl

theorem mixed_row_code251_index005 :
    MixedNaturalRow directData (251 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 251 5 3699 (55,14) 1
  · change directData.mixedMaps[251]!.pairNumbers[5]! = 3699
    rw [mixed_numbers_code251]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,14) 3 3 8 12 251
      masks055 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[251]!.signs[5]! = 1
    rw [mixed_signs_code251]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code251 :
    ∀ i : Fin ((mixedCoordinates directData).gram 251).dimension,
      MixedRowSound directData (251 : Fin 256) i := by
  apply mixed_rows_of_natural directData 251 6 mixed_dimension_code251
  intro j
  fin_cases j
  · exact mixed_row_code251_index000
  · exact mixed_row_code251_index001
  · exact mixed_row_code251_index002
  · exact mixed_row_code251_index003
  · exact mixed_row_code251_index004
  · exact mixed_row_code251_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
