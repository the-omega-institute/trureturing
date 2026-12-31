/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart14
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart14.holo_row_code126_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code126_index000 :
    HoloNaturalRow directData (126 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 126 0 623 (sortPair 9 65) 1
  · change directData.holoMaps[126]!.pairNumbers[0]! = 623
    rw [holo_numbers_code126]
    decide
  · exact row_decode_of_list_query directData 623 (sortPair 9 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 65) 12 4 2 3 126
      masks009 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[126]!.signs[0]! = 1
    rw [holo_signs_code126]
    decide
  · exact Or.inl rfl

theorem holo_row_code126_index001 :
    HoloNaturalRow directData (126 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 126 1 1370 (sortPair 24 62) 1
  · change directData.holoMaps[126]!.pairNumbers[1]! = 1370
    rw [holo_numbers_code126]
    decide
  · exact row_decode_of_list_query directData 1370 (sortPair 24 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 62) 10 2 4 5 126
      masks024 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[126]!.signs[1]! = 1
    rw [holo_signs_code126]
    decide
  · exact Or.inl rfl

theorem holo_row_code126_index002 :
    HoloNaturalRow directData (126 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 126 2 1528 (sortPair 28 58) 1
  · change directData.holoMaps[126]!.pairNumbers[2]! = 1528
    rw [holo_numbers_code126]
    decide
  · exact row_decode_of_list_query directData 1528 (sortPair 28 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 58) 6 6 8 1 126
      masks028 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[126]!.signs[2]! = 1
    rw [holo_signs_code126]
    decide
  · exact Or.inl rfl

theorem holo_rows_code126 :
    ∀ i : Fin ((holoCoordinates directData).gram 126).dimension,
      HoloRowSound directData (126 : Fin 256) i := by
  apply holo_rows_of_natural directData 126 3 holo_dimension_code126
  intro j
  fin_cases j
  · exact holo_row_code126_index000
  · exact holo_row_code126_index001
  · exact holo_row_code126_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code126_index000 :
    MixedNaturalRow directData (126 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 126 0 668 (9,65) 1
  · change directData.mixedMaps[126]!.pairNumbers[0]! = 668
    rw [mixed_numbers_code126]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,65) 12 4 2 3 126
      masks009 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[126]!.signs[0]! = 1
    rw [mixed_signs_code126]
    decide
  · exact Or.inl rfl

theorem mixed_row_code126_index001 :
    MixedNaturalRow directData (126 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 126 1 1670 (24,62) 1
  · change directData.mixedMaps[126]!.pairNumbers[1]! = 1670
    rw [mixed_numbers_code126]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,62) 10 2 4 5 126
      masks024 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[126]!.signs[1]! = 1
    rw [mixed_signs_code126]
    decide
  · exact Or.inl rfl

theorem mixed_row_code126_index002 :
    MixedNaturalRow directData (126 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 126 2 1934 (28,58) 1
  · change directData.mixedMaps[126]!.pairNumbers[2]! = 1934
    rw [mixed_numbers_code126]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,58) 6 6 8 1 126
      masks028 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[126]!.signs[2]! = 1
    rw [mixed_signs_code126]
    decide
  · exact Or.inl rfl

theorem mixed_row_code126_index003 :
    MixedNaturalRow directData (126 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 126 3 3914 (58,28) 1
  · change directData.mixedMaps[126]!.pairNumbers[3]! = 3914
    rw [mixed_numbers_code126]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,28) 8 1 6 6 126
      masks058 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[126]!.signs[3]! = 1
    rw [mixed_signs_code126]
    decide
  · exact Or.inl rfl

theorem mixed_row_code126_index004 :
    MixedNaturalRow directData (126 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 126 4 4178 (62,24) 1
  · change directData.mixedMaps[126]!.pairNumbers[4]! = 4178
    rw [mixed_numbers_code126]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,24) 4 5 10 2 126
      masks062 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[126]!.signs[4]! = 1
    rw [mixed_signs_code126]
    decide
  · exact Or.inl rfl

theorem mixed_row_code126_index005 :
    MixedNaturalRow directData (126 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 126 5 4364 (65,9) 1
  · change directData.mixedMaps[126]!.pairNumbers[5]! = 4364
    rw [mixed_numbers_code126]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,9) 2 3 12 4 126
      masks065 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[126]!.signs[5]! = 1
    rw [mixed_signs_code126]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code126 :
    ∀ i : Fin ((mixedCoordinates directData).gram 126).dimension,
      MixedRowSound directData (126 : Fin 256) i := by
  apply mixed_rows_of_natural directData 126 6 mixed_dimension_code126
  intro j
  fin_cases j
  · exact mixed_row_code126_index000
  · exact mixed_row_code126_index001
  · exact mixed_row_code126_index002
  · exact mixed_row_code126_index003
  · exact mixed_row_code126_index004
  · exact mixed_row_code126_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
