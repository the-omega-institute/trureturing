/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart06.holo_row_code182_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code182_index000 :
    HoloNaturalRow directData (182 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 182 0 506 (sortPair 7 65) 1
  · change directData.holoMaps[182]!.pairNumbers[0]! = 506
    rw [holo_numbers_code182]
    decide
  · exact row_decode_of_list_query directData 506 (sortPair 7 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 65) 4 8 2 3 182
      masks007 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[182]!.signs[0]! = 1
    rw [holo_signs_code182]
    decide
  · exact Or.inl rfl

theorem holo_row_code182_index001 :
    HoloNaturalRow directData (182 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 182 1 1452 (sortPair 26 61) 1
  · change directData.holoMaps[182]!.pairNumbers[1]! = 1452
    rw [holo_numbers_code182]
    decide
  · exact row_decode_of_list_query directData 1452 (sortPair 26 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 61) 2 10 4 1 182
      masks026 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[182]!.signs[1]! = 1
    rw [holo_signs_code182]
    decide
  · exact Or.inl rfl

theorem holo_row_code182_index002 :
    HoloNaturalRow directData (182 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 182 2 1491 (sortPair 27 60) 1
  · change directData.holoMaps[182]!.pairNumbers[2]! = 1491
    rw [holo_numbers_code182]
    decide
  · exact row_decode_of_list_query directData 1491 (sortPair 27 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 60) 6 2 0 9 182
      masks027 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[182]!.signs[2]! = 1
    rw [holo_signs_code182]
    decide
  · exact Or.inl rfl

theorem holo_rows_code182 :
    ∀ i : Fin ((holoCoordinates directData).gram 182).dimension,
      HoloRowSound directData (182 : Fin 256) i := by
  apply holo_rows_of_natural directData 182 3 holo_dimension_code182
  intro j
  fin_cases j
  · exact holo_row_code182_index000
  · exact holo_row_code182_index001
  · exact holo_row_code182_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code182_index000 :
    MixedNaturalRow directData (182 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 182 0 534 (7,65) 1
  · change directData.mixedMaps[182]!.pairNumbers[0]! = 534
    rw [mixed_numbers_code182]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,65) 4 8 2 3 182
      masks007 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[182]!.signs[0]! = 1
    rw [mixed_signs_code182]
    decide
  · exact Or.inl rfl

theorem mixed_row_code182_index001 :
    MixedNaturalRow directData (182 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 182 1 1803 (26,61) 1
  · change directData.mixedMaps[182]!.pairNumbers[1]! = 1803
    rw [mixed_numbers_code182]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,61) 2 10 4 1 182
      masks026 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[182]!.signs[1]! = 1
    rw [mixed_signs_code182]
    decide
  · exact Or.inl rfl

theorem mixed_row_code182_index002 :
    MixedNaturalRow directData (182 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 182 2 1869 (27,60) 1
  · change directData.mixedMaps[182]!.pairNumbers[2]! = 1869
    rw [mixed_numbers_code182]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,60) 6 2 0 9 182
      masks027 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[182]!.signs[2]! = 1
    rw [mixed_signs_code182]
    decide
  · exact Or.inl rfl

theorem mixed_row_code182_index003 :
    MixedNaturalRow directData (182 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 182 3 4047 (60,27) 1
  · change directData.mixedMaps[182]!.pairNumbers[3]! = 4047
    rw [mixed_numbers_code182]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,27) 0 9 6 2 182
      masks060 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[182]!.signs[3]! = 1
    rw [mixed_signs_code182]
    decide
  · exact Or.inl rfl

theorem mixed_row_code182_index004 :
    MixedNaturalRow directData (182 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 182 4 4113 (61,26) 1
  · change directData.mixedMaps[182]!.pairNumbers[4]! = 4113
    rw [mixed_numbers_code182]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,26) 4 1 2 10 182
      masks061 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[182]!.signs[4]! = 1
    rw [mixed_signs_code182]
    decide
  · exact Or.inl rfl

theorem mixed_row_code182_index005 :
    MixedNaturalRow directData (182 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 182 5 4362 (65,7) 1
  · change directData.mixedMaps[182]!.pairNumbers[5]! = 4362
    rw [mixed_numbers_code182]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,7) 2 3 4 8 182
      masks065 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[182]!.signs[5]! = 1
    rw [mixed_signs_code182]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code182 :
    ∀ i : Fin ((mixedCoordinates directData).gram 182).dimension,
      MixedRowSound directData (182 : Fin 256) i := by
  apply mixed_rows_of_natural directData 182 6 mixed_dimension_code182
  intro j
  fin_cases j
  · exact mixed_row_code182_index000
  · exact mixed_row_code182_index001
  · exact mixed_row_code182_index002
  · exact mixed_row_code182_index003
  · exact mixed_row_code182_index004
  · exact mixed_row_code182_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
