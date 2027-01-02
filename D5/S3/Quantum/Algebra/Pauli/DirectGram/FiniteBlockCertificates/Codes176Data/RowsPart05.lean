/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart05.holo_row_code181_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code181_index000 :
    HoloNaturalRow directData (181 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 181 0 497 (sortPair 7 56) 1
  · change directData.holoMaps[181]!.pairNumbers[0]! = 497
    rw [holo_numbers_code181]
    decide
  · exact row_decode_of_list_query directData 497 (sortPair 7 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 56) 4 8 1 3 181
      masks007 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[181]!.signs[0]! = 1
    rw [holo_signs_code181]
    decide
  · exact Or.inl rfl

theorem holo_row_code181_index001 :
    HoloNaturalRow directData (181 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 181 1 1701 (sortPair 33 51) 1
  · change directData.holoMaps[181]!.pairNumbers[1]! = 1701
    rw [holo_numbers_code181]
    decide
  · exact row_decode_of_list_query directData 1701 (sortPair 33 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 51) 0 10 5 1 181
      masks033 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[181]!.signs[1]! = 1
    rw [holo_signs_code181]
    decide
  · exact Or.inl rfl

theorem holo_row_code181_index002 :
    HoloNaturalRow directData (181 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 181 2 1733 (sortPair 34 50) 1
  · change directData.holoMaps[181]!.pairNumbers[2]! = 1733
    rw [holo_numbers_code181]
    decide
  · exact row_decode_of_list_query directData 1733 (sortPair 34 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 50) 4 2 1 9 181
      masks034 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[181]!.signs[2]! = 1
    rw [holo_signs_code181]
    decide
  · exact Or.inl rfl

theorem holo_rows_code181 :
    ∀ i : Fin ((holoCoordinates directData).gram 181).dimension,
      HoloRowSound directData (181 : Fin 256) i := by
  apply holo_rows_of_natural directData 181 3 holo_dimension_code181
  intro j
  fin_cases j
  · exact holo_row_code181_index000
  · exact holo_row_code181_index001
  · exact holo_row_code181_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code181_index000 :
    MixedNaturalRow directData (181 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 181 0 525 (7,56) 1
  · change directData.mixedMaps[181]!.pairNumbers[0]! = 525
    rw [mixed_numbers_code181]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,56) 4 8 1 3 181
      masks007 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[181]!.signs[0]! = 1
    rw [mixed_signs_code181]
    decide
  · exact Or.inl rfl

theorem mixed_row_code181_index001 :
    MixedNaturalRow directData (181 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 181 1 2262 (33,51) 1
  · change directData.mixedMaps[181]!.pairNumbers[1]! = 2262
    rw [mixed_numbers_code181]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,51) 0 10 5 1 181
      masks033 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[181]!.signs[1]! = 1
    rw [mixed_signs_code181]
    decide
  · exact Or.inl rfl

theorem mixed_row_code181_index002 :
    MixedNaturalRow directData (181 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 181 2 2328 (34,50) 1
  · change directData.mixedMaps[181]!.pairNumbers[2]! = 2328
    rw [mixed_numbers_code181]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,50) 4 2 1 9 181
      masks034 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[181]!.signs[2]! = 1
    rw [mixed_signs_code181]
    decide
  · exact Or.inl rfl

theorem mixed_row_code181_index003 :
    MixedNaturalRow directData (181 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 181 3 3384 (50,34) 1
  · change directData.mixedMaps[181]!.pairNumbers[3]! = 3384
    rw [mixed_numbers_code181]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,34) 1 9 4 2 181
      masks050 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[181]!.signs[3]! = 1
    rw [mixed_signs_code181]
    decide
  · exact Or.inl rfl

theorem mixed_row_code181_index004 :
    MixedNaturalRow directData (181 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 181 4 3450 (51,33) 1
  · change directData.mixedMaps[181]!.pairNumbers[4]! = 3450
    rw [mixed_numbers_code181]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,33) 5 1 0 10 181
      masks051 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[181]!.signs[4]! = 1
    rw [mixed_signs_code181]
    decide
  · exact Or.inl rfl

theorem mixed_row_code181_index005 :
    MixedNaturalRow directData (181 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 181 5 3759 (56,7) 1
  · change directData.mixedMaps[181]!.pairNumbers[5]! = 3759
    rw [mixed_numbers_code181]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,7) 1 3 4 8 181
      masks056 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[181]!.signs[5]! = 1
    rw [mixed_signs_code181]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code181 :
    ∀ i : Fin ((mixedCoordinates directData).gram 181).dimension,
      MixedRowSound directData (181 : Fin 256) i := by
  apply mixed_rows_of_natural directData 181 6 mixed_dimension_code181
  intro j
  fin_cases j
  · exact mixed_row_code181_index000
  · exact mixed_row_code181_index001
  · exact mixed_row_code181_index002
  · exact mixed_row_code181_index003
  · exact mixed_row_code181_index004
  · exact mixed_row_code181_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
