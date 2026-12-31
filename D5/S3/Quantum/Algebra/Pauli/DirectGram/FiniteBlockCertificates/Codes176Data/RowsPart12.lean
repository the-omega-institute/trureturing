/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart12
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart12.holo_row_code188_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code188_index000 :
    HoloNaturalRow directData (188 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 188 0 447 (sortPair 6 66) 1
  · change directData.holoMaps[188]!.pairNumbers[0]! = 447
    rw [holo_numbers_code188]
    decide
  · exact row_decode_of_list_query directData 447 (sortPair 6 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 66) 12 8 0 3 188
      masks006 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[188]!.signs[0]! = 1
    rw [holo_signs_code188]
    decide
  · exact Or.inl rfl

theorem holo_row_code188_index001 :
    HoloNaturalRow directData (188 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 188 1 1677 (sortPair 32 61) 1
  · change directData.holoMaps[188]!.pairNumbers[1]! = 1677
    rw [holo_numbers_code188]
    decide
  · exact row_decode_of_list_query directData 1677 (sortPair 32 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 61) 8 10 4 1 188
      masks032 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[188]!.signs[1]! = 1
    rw [holo_signs_code188]
    decide
  · exact Or.inl rfl

theorem holo_row_code188_index002 :
    HoloNaturalRow directData (188 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 188 2 1742 (sortPair 34 59) 1
  · change directData.holoMaps[188]!.pairNumbers[2]! = 1742
    rw [holo_numbers_code188]
    decide
  · exact row_decode_of_list_query directData 1742 (sortPair 34 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 59) 4 2 8 9 188
      masks034 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[188]!.signs[2]! = 1
    rw [holo_signs_code188]
    decide
  · exact Or.inl rfl

theorem holo_rows_code188 :
    ∀ i : Fin ((holoCoordinates directData).gram 188).dimension,
      HoloRowSound directData (188 : Fin 256) i := by
  apply holo_rows_of_natural directData 188 3 holo_dimension_code188
  intro j
  fin_cases j
  · exact holo_row_code188_index000
  · exact holo_row_code188_index001
  · exact holo_row_code188_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code188_index000 :
    MixedNaturalRow directData (188 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 188 0 468 (6,66) 1
  · change directData.mixedMaps[188]!.pairNumbers[0]! = 468
    rw [mixed_numbers_code188]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,66) 12 8 0 3 188
      masks006 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[188]!.signs[0]! = 1
    rw [mixed_signs_code188]
    decide
  · exact Or.inl rfl

theorem mixed_row_code188_index001 :
    MixedNaturalRow directData (188 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 188 1 2205 (32,61) 1
  · change directData.mixedMaps[188]!.pairNumbers[1]! = 2205
    rw [mixed_numbers_code188]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,61) 8 10 4 1 188
      masks032 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[188]!.signs[1]! = 1
    rw [mixed_signs_code188]
    decide
  · exact Or.inl rfl

theorem mixed_row_code188_index002 :
    MixedNaturalRow directData (188 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 188 2 2337 (34,59) 1
  · change directData.mixedMaps[188]!.pairNumbers[2]! = 2337
    rw [mixed_numbers_code188]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,59) 4 2 8 9 188
      masks034 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[188]!.signs[2]! = 1
    rw [mixed_signs_code188]
    decide
  · exact Or.inl rfl

theorem mixed_row_code188_index003 :
    MixedNaturalRow directData (188 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 188 3 3987 (59,34) 1
  · change directData.mixedMaps[188]!.pairNumbers[3]! = 3987
    rw [mixed_numbers_code188]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,34) 8 9 4 2 188
      masks059 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[188]!.signs[3]! = 1
    rw [mixed_signs_code188]
    decide
  · exact Or.inl rfl

theorem mixed_row_code188_index004 :
    MixedNaturalRow directData (188 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 188 4 4119 (61,32) 1
  · change directData.mixedMaps[188]!.pairNumbers[4]! = 4119
    rw [mixed_numbers_code188]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,32) 4 1 8 10 188
      masks061 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[188]!.signs[4]! = 1
    rw [mixed_signs_code188]
    decide
  · exact Or.inl rfl

theorem mixed_row_code188_index005 :
    MixedNaturalRow directData (188 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 188 5 4428 (66,6) 1
  · change directData.mixedMaps[188]!.pairNumbers[5]! = 4428
    rw [mixed_numbers_code188]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,6) 0 3 12 8 188
      masks066 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[188]!.signs[5]! = 1
    rw [mixed_signs_code188]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code188 :
    ∀ i : Fin ((mixedCoordinates directData).gram 188).dimension,
      MixedRowSound directData (188 : Fin 256) i := by
  apply mixed_rows_of_natural directData 188 6 mixed_dimension_code188
  intro j
  fin_cases j
  · exact mixed_row_code188_index000
  · exact mixed_row_code188_index001
  · exact mixed_row_code188_index002
  · exact mixed_row_code188_index003
  · exact mixed_row_code188_index004
  · exact mixed_row_code188_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
