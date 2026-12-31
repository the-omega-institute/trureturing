/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart14
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart14.holo_row_code190_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code190_index000 :
    HoloNaturalRow directData (190 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 190 0 446 (sortPair 6 65) 1
  · change directData.holoMaps[190]!.pairNumbers[0]! = 446
    rw [holo_numbers_code190]
    decide
  · exact row_decode_of_list_query directData 446 (sortPair 6 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 65) 12 8 2 3 190
      masks006 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[190]!.signs[0]! = 1
    rw [holo_signs_code190]
    decide
  · exact Or.inl rfl

theorem holo_row_code190_index001 :
    HoloNaturalRow directData (190 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 190 1 1411 (sortPair 25 61) 1
  · change directData.holoMaps[190]!.pairNumbers[1]! = 1411
    rw [holo_numbers_code190]
    decide
  · exact row_decode_of_list_query directData 1411 (sortPair 25 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 61) 10 10 4 1 190
      masks025 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[190]!.signs[1]! = 1
    rw [holo_signs_code190]
    decide
  · exact Or.inl rfl

theorem holo_row_code190_index002 :
    HoloNaturalRow directData (190 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 190 2 1490 (sortPair 27 59) 1
  · change directData.holoMaps[190]!.pairNumbers[2]! = 1490
    rw [holo_numbers_code190]
    decide
  · exact row_decode_of_list_query directData 1490 (sortPair 27 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 59) 6 2 8 9 190
      masks027 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[190]!.signs[2]! = 1
    rw [holo_signs_code190]
    decide
  · exact Or.inl rfl

theorem holo_rows_code190 :
    ∀ i : Fin ((holoCoordinates directData).gram 190).dimension,
      HoloRowSound directData (190 : Fin 256) i := by
  apply holo_rows_of_natural directData 190 3 holo_dimension_code190
  intro j
  fin_cases j
  · exact holo_row_code190_index000
  · exact holo_row_code190_index001
  · exact holo_row_code190_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code190_index000 :
    MixedNaturalRow directData (190 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 190 0 467 (6,65) 1
  · change directData.mixedMaps[190]!.pairNumbers[0]! = 467
    rw [mixed_numbers_code190]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,65) 12 8 2 3 190
      masks006 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[190]!.signs[0]! = 1
    rw [mixed_signs_code190]
    decide
  · exact Or.inl rfl

theorem mixed_row_code190_index001 :
    MixedNaturalRow directData (190 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 190 1 1736 (25,61) 1
  · change directData.mixedMaps[190]!.pairNumbers[1]! = 1736
    rw [mixed_numbers_code190]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,61) 10 10 4 1 190
      masks025 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[190]!.signs[1]! = 1
    rw [mixed_signs_code190]
    decide
  · exact Or.inl rfl

theorem mixed_row_code190_index002 :
    MixedNaturalRow directData (190 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 190 2 1868 (27,59) 1
  · change directData.mixedMaps[190]!.pairNumbers[2]! = 1868
    rw [mixed_numbers_code190]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,59) 6 2 8 9 190
      masks027 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[190]!.signs[2]! = 1
    rw [mixed_signs_code190]
    decide
  · exact Or.inl rfl

theorem mixed_row_code190_index003 :
    MixedNaturalRow directData (190 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 190 3 3980 (59,27) 1
  · change directData.mixedMaps[190]!.pairNumbers[3]! = 3980
    rw [mixed_numbers_code190]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,27) 8 9 6 2 190
      masks059 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[190]!.signs[3]! = 1
    rw [mixed_signs_code190]
    decide
  · exact Or.inl rfl

theorem mixed_row_code190_index004 :
    MixedNaturalRow directData (190 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 190 4 4112 (61,25) 1
  · change directData.mixedMaps[190]!.pairNumbers[4]! = 4112
    rw [mixed_numbers_code190]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,25) 4 1 10 10 190
      masks061 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[190]!.signs[4]! = 1
    rw [mixed_signs_code190]
    decide
  · exact Or.inl rfl

theorem mixed_row_code190_index005 :
    MixedNaturalRow directData (190 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 190 5 4361 (65,6) 1
  · change directData.mixedMaps[190]!.pairNumbers[5]! = 4361
    rw [mixed_numbers_code190]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,6) 2 3 12 8 190
      masks065 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[190]!.signs[5]! = 1
    rw [mixed_signs_code190]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code190 :
    ∀ i : Fin ((mixedCoordinates directData).gram 190).dimension,
      MixedRowSound directData (190 : Fin 256) i := by
  apply mixed_rows_of_natural directData 190 6 mixed_dimension_code190
  intro j
  fin_cases j
  · exact mixed_row_code190_index000
  · exact mixed_row_code190_index001
  · exact mixed_row_code190_index002
  · exact mixed_row_code190_index003
  · exact mixed_row_code190_index004
  · exact mixed_row_code190_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
