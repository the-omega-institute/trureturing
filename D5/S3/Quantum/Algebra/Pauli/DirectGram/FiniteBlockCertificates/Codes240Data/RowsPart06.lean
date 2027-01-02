/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/RowsPart06.holo_row_code246_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code246_index000 :
    HoloNaturalRow directData (246 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 246 0 736 (sortPair 11 65) 1
  · change directData.holoMaps[246]!.pairNumbers[0]! = 736
    rw [holo_numbers_code246]
    decide
  · exact row_decode_of_list_query directData 736 (sortPair 11 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 65) 4 12 2 3 246
      masks011 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[246]!.signs[0]! = 1
    rw [holo_signs_code246]
    decide
  · exact Or.inl rfl

theorem holo_row_code246_index001 :
    HoloNaturalRow directData (246 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 246 1 1453 (sortPair 26 62) 1
  · change directData.holoMaps[246]!.pairNumbers[1]! = 1453
    rw [holo_numbers_code246]
    decide
  · exact row_decode_of_list_query directData 1453 (sortPair 26 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 62) 2 10 4 5 246
      masks026 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[246]!.signs[1]! = 1
    rw [holo_signs_code246]
    decide
  · exact Or.inl rfl

theorem holo_row_code246_index002 :
    HoloNaturalRow directData (246 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 246 2 1530 (sortPair 28 60) 1
  · change directData.holoMaps[246]!.pairNumbers[2]! = 1530
    rw [holo_numbers_code246]
    decide
  · exact row_decode_of_list_query directData 1530 (sortPair 28 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 60) 6 6 0 9 246
      masks028 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[246]!.signs[2]! = 1
    rw [holo_signs_code246]
    decide
  · exact Or.inl rfl

theorem holo_rows_code246 :
    ∀ i : Fin ((holoCoordinates directData).gram 246).dimension,
      HoloRowSound directData (246 : Fin 256) i := by
  apply holo_rows_of_natural directData 246 3 holo_dimension_code246
  intro j
  fin_cases j
  · exact holo_row_code246_index000
  · exact holo_row_code246_index001
  · exact holo_row_code246_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code246_index000 :
    MixedNaturalRow directData (246 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 246 0 802 (11,65) 1
  · change directData.mixedMaps[246]!.pairNumbers[0]! = 802
    rw [mixed_numbers_code246]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,65) 4 12 2 3 246
      masks011 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[246]!.signs[0]! = 1
    rw [mixed_signs_code246]
    decide
  · exact Or.inl rfl

theorem mixed_row_code246_index001 :
    MixedNaturalRow directData (246 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 246 1 1804 (26,62) 1
  · change directData.mixedMaps[246]!.pairNumbers[1]! = 1804
    rw [mixed_numbers_code246]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,62) 2 10 4 5 246
      masks026 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[246]!.signs[1]! = 1
    rw [mixed_signs_code246]
    decide
  · exact Or.inl rfl

theorem mixed_row_code246_index002 :
    MixedNaturalRow directData (246 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 246 2 1936 (28,60) 1
  · change directData.mixedMaps[246]!.pairNumbers[2]! = 1936
    rw [mixed_numbers_code246]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,60) 6 6 0 9 246
      masks028 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[246]!.signs[2]! = 1
    rw [mixed_signs_code246]
    decide
  · exact Or.inl rfl

theorem mixed_row_code246_index003 :
    MixedNaturalRow directData (246 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 246 3 4048 (60,28) 1
  · change directData.mixedMaps[246]!.pairNumbers[3]! = 4048
    rw [mixed_numbers_code246]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,28) 0 9 6 6 246
      masks060 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[246]!.signs[3]! = 1
    rw [mixed_signs_code246]
    decide
  · exact Or.inl rfl

theorem mixed_row_code246_index004 :
    MixedNaturalRow directData (246 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 246 4 4180 (62,26) 1
  · change directData.mixedMaps[246]!.pairNumbers[4]! = 4180
    rw [mixed_numbers_code246]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,26) 4 5 2 10 246
      masks062 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[246]!.signs[4]! = 1
    rw [mixed_signs_code246]
    decide
  · exact Or.inl rfl

theorem mixed_row_code246_index005 :
    MixedNaturalRow directData (246 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 246 5 4366 (65,11) 1
  · change directData.mixedMaps[246]!.pairNumbers[5]! = 4366
    rw [mixed_numbers_code246]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,11) 2 3 4 12 246
      masks065 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[246]!.signs[5]! = 1
    rw [mixed_signs_code246]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code246 :
    ∀ i : Fin ((mixedCoordinates directData).gram 246).dimension,
      MixedRowSound directData (246 : Fin 256) i := by
  apply mixed_rows_of_natural directData 246 6 mixed_dimension_code246
  intro j
  fin_cases j
  · exact mixed_row_code246_index000
  · exact mixed_row_code246_index001
  · exact mixed_row_code246_index002
  · exact mixed_row_code246_index003
  · exact mixed_row_code246_index004
  · exact mixed_row_code246_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
