/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart13
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart13.holo_row_code061_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code061_index000 :
    HoloNaturalRow directData (61 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 61 0 376 (sortPair 5 56) 1
  · change directData.holoMaps[61]!.pairNumbers[0]! = 376
    rw [holo_numbers_code061]
    decide
  · exact row_decode_of_list_query directData 376 (sortPair 5 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 56) 12 0 1 3 61
      masks005 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[61]!.signs[0]! = 1
    rw [holo_signs_code061]
    decide
  · exact Or.inl rfl

theorem holo_row_code061_index001 :
    HoloNaturalRow directData (61 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 61 1 1632 (sortPair 31 51) 1
  · change directData.holoMaps[61]!.pairNumbers[1]! = 1632
    rw [holo_numbers_code061]
    decide
  · exact row_decode_of_list_query directData 1632 (sortPair 31 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 51) 8 2 5 1 61
      masks031 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[61]!.signs[1]! = 1
    rw [holo_signs_code061]
    decide
  · exact Or.inl rfl

theorem holo_row_code061_index002 :
    HoloNaturalRow directData (61 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 61 2 1731 (sortPair 34 48) 1
  · change directData.holoMaps[61]!.pairNumbers[2]! = 1731
    rw [holo_numbers_code061]
    decide
  · exact row_decode_of_list_query directData 1731 (sortPair 34 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 48) 4 2 9 1 61
      masks034 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[61]!.signs[2]! = 1
    rw [holo_signs_code061]
    decide
  · exact Or.inl rfl

theorem holo_rows_code061 :
    ∀ i : Fin ((holoCoordinates directData).gram 61).dimension,
      HoloRowSound directData (61 : Fin 256) i := by
  apply holo_rows_of_natural directData 61 3 holo_dimension_code061
  intro j
  fin_cases j
  · exact holo_row_code061_index000
  · exact holo_row_code061_index001
  · exact holo_row_code061_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code061_index000 :
    MixedNaturalRow directData (61 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 61 0 391 (5,56) 1
  · change directData.mixedMaps[61]!.pairNumbers[0]! = 391
    rw [mixed_numbers_code061]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,56) 12 0 1 3 61
      masks005 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[61]!.signs[0]! = 1
    rw [mixed_signs_code061]
    decide
  · exact Or.inl rfl

theorem mixed_row_code061_index001 :
    MixedNaturalRow directData (61 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 61 1 2128 (31,51) 1
  · change directData.mixedMaps[61]!.pairNumbers[1]! = 2128
    rw [mixed_numbers_code061]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,51) 8 2 5 1 61
      masks031 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[61]!.signs[1]! = 1
    rw [mixed_signs_code061]
    decide
  · exact Or.inl rfl

theorem mixed_row_code061_index002 :
    MixedNaturalRow directData (61 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 61 2 2326 (34,48) 1
  · change directData.mixedMaps[61]!.pairNumbers[2]! = 2326
    rw [mixed_numbers_code061]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,48) 4 2 9 1 61
      masks034 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[61]!.signs[2]! = 1
    rw [mixed_signs_code061]
    decide
  · exact Or.inl rfl

theorem mixed_row_code061_index003 :
    MixedNaturalRow directData (61 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 61 3 3250 (48,34) 1
  · change directData.mixedMaps[61]!.pairNumbers[3]! = 3250
    rw [mixed_numbers_code061]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,34) 9 1 4 2 61
      masks048 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[61]!.signs[3]! = 1
    rw [mixed_signs_code061]
    decide
  · exact Or.inl rfl

theorem mixed_row_code061_index004 :
    MixedNaturalRow directData (61 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 61 4 3448 (51,31) 1
  · change directData.mixedMaps[61]!.pairNumbers[4]! = 3448
    rw [mixed_numbers_code061]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,31) 5 1 8 2 61
      masks051 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[61]!.signs[4]! = 1
    rw [mixed_signs_code061]
    decide
  · exact Or.inl rfl

theorem mixed_row_code061_index005 :
    MixedNaturalRow directData (61 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 61 5 3757 (56,5) 1
  · change directData.mixedMaps[61]!.pairNumbers[5]! = 3757
    rw [mixed_numbers_code061]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,5) 1 3 12 0 61
      masks056 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[61]!.signs[5]! = 1
    rw [mixed_signs_code061]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code061 :
    ∀ i : Fin ((mixedCoordinates directData).gram 61).dimension,
      MixedRowSound directData (61 : Fin 256) i := by
  apply mixed_rows_of_natural directData 61 6 mixed_dimension_code061
  intro j
  fin_cases j
  · exact mixed_row_code061_index000
  · exact mixed_row_code061_index001
  · exact mixed_row_code061_index002
  · exact mixed_row_code061_index003
  · exact mixed_row_code061_index004
  · exact mixed_row_code061_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
