/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart08.holo_row_code120_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code120_index000 :
    HoloNaturalRow directData (120 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 120 0 846 (sortPair 13 66) 1
  · change directData.holoMaps[120]!.pairNumbers[0]! = 846
    rw [holo_numbers_code120]
    decide
  · exact row_decode_of_list_query directData 846 (sortPair 13 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 66) 8 4 0 3 120
      masks013 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[120]!.signs[0]! = 1
    rw [holo_signs_code120]
    decide
  · exact Or.inl rfl

theorem holo_row_code120_index001 :
    HoloNaturalRow directData (120 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 120 1 1644 (sortPair 31 63) 1
  · change directData.holoMaps[120]!.pairNumbers[1]! = 1644
    rw [holo_numbers_code120]
    decide
  · exact row_decode_of_list_query directData 1644 (sortPair 31 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 63) 8 2 0 5 120
      masks031 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[120]!.signs[1]! = 1
    rw [holo_signs_code120]
    decide
  · exact Or.inl rfl

theorem holo_row_code120_index002 :
    HoloNaturalRow directData (120 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 120 2 1804 (sortPair 36 58) 1
  · change directData.holoMaps[120]!.pairNumbers[2]! = 1804
    rw [holo_numbers_code120]
    decide
  · exact row_decode_of_list_query directData 1804 (sortPair 36 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 58) 0 6 8 1 120
      masks036 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[120]!.signs[2]! = 1
    rw [holo_signs_code120]
    decide
  · exact Or.inl rfl

theorem holo_rows_code120 :
    ∀ i : Fin ((holoCoordinates directData).gram 120).dimension,
      HoloRowSound directData (120 : Fin 256) i := by
  apply holo_rows_of_natural directData 120 3 holo_dimension_code120
  intro j
  fin_cases j
  · exact holo_row_code120_index000
  · exact holo_row_code120_index001
  · exact holo_row_code120_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code120_index000 :
    MixedNaturalRow directData (120 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 120 0 937 (13,66) 1
  · change directData.mixedMaps[120]!.pairNumbers[0]! = 937
    rw [mixed_numbers_code120]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,66) 8 4 0 3 120
      masks013 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[120]!.signs[0]! = 1
    rw [mixed_signs_code120]
    decide
  · exact Or.inl rfl

theorem mixed_row_code120_index001 :
    MixedNaturalRow directData (120 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 120 1 2140 (31,63) 1
  · change directData.mixedMaps[120]!.pairNumbers[1]! = 2140
    rw [mixed_numbers_code120]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,63) 8 2 0 5 120
      masks031 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[120]!.signs[1]! = 1
    rw [mixed_signs_code120]
    decide
  · exact Or.inl rfl

theorem mixed_row_code120_index002 :
    MixedNaturalRow directData (120 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 120 2 2470 (36,58) 1
  · change directData.mixedMaps[120]!.pairNumbers[2]! = 2470
    rw [mixed_numbers_code120]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,58) 0 6 8 1 120
      masks036 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[120]!.signs[2]! = 1
    rw [mixed_signs_code120]
    decide
  · exact Or.inl rfl

theorem mixed_row_code120_index003 :
    MixedNaturalRow directData (120 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 120 3 3922 (58,36) 1
  · change directData.mixedMaps[120]!.pairNumbers[3]! = 3922
    rw [mixed_numbers_code120]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,36) 8 1 0 6 120
      masks058 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[120]!.signs[3]! = 1
    rw [mixed_signs_code120]
    decide
  · exact Or.inl rfl

theorem mixed_row_code120_index004 :
    MixedNaturalRow directData (120 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 120 4 4252 (63,31) 1
  · change directData.mixedMaps[120]!.pairNumbers[4]! = 4252
    rw [mixed_numbers_code120]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,31) 0 5 8 2 120
      masks063 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[120]!.signs[4]! = 1
    rw [mixed_signs_code120]
    decide
  · exact Or.inl rfl

theorem mixed_row_code120_index005 :
    MixedNaturalRow directData (120 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 120 5 4435 (66,13) 1
  · change directData.mixedMaps[120]!.pairNumbers[5]! = 4435
    rw [mixed_numbers_code120]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,13) 0 3 8 4 120
      masks066 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[120]!.signs[5]! = 1
    rw [mixed_signs_code120]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code120 :
    ∀ i : Fin ((mixedCoordinates directData).gram 120).dimension,
      MixedRowSound directData (120 : Fin 256) i := by
  apply mixed_rows_of_natural directData 120 6 mixed_dimension_code120
  intro j
  fin_cases j
  · exact mixed_row_code120_index000
  · exact mixed_row_code120_index001
  · exact mixed_row_code120_index002
  · exact mixed_row_code120_index003
  · exact mixed_row_code120_index004
  · exact mixed_row_code120_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
