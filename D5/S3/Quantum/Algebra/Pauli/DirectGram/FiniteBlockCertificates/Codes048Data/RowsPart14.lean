/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart14
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart14.holo_row_code062_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code062_index000 :
    HoloNaturalRow directData (62 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 62 0 385 (sortPair 5 65) 1
  · change directData.holoMaps[62]!.pairNumbers[0]! = 385
    rw [holo_numbers_code062]
    decide
  · exact row_decode_of_list_query directData 385 (sortPair 5 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 65) 12 0 2 3 62
      masks005 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[62]!.signs[0]! = 1
    rw [holo_signs_code062]
    decide
  · exact Or.inl rfl

theorem holo_row_code062_index001 :
    HoloNaturalRow directData (62 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 62 1 1369 (sortPair 24 61) 1
  · change directData.holoMaps[62]!.pairNumbers[1]! = 1369
    rw [holo_numbers_code062]
    decide
  · exact row_decode_of_list_query directData 1369 (sortPair 24 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 61) 10 2 4 1 62
      masks024 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[62]!.signs[1]! = 1
    rw [holo_signs_code062]
    decide
  · exact Or.inl rfl

theorem holo_row_code062_index002 :
    HoloNaturalRow directData (62 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 62 2 1489 (sortPair 27 58) 1
  · change directData.holoMaps[62]!.pairNumbers[2]! = 1489
    rw [holo_numbers_code062]
    decide
  · exact row_decode_of_list_query directData 1489 (sortPair 27 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 58) 6 2 8 1 62
      masks027 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[62]!.signs[2]! = 1
    rw [holo_signs_code062]
    decide
  · exact Or.inl rfl

theorem holo_rows_code062 :
    ∀ i : Fin ((holoCoordinates directData).gram 62).dimension,
      HoloRowSound directData (62 : Fin 256) i := by
  apply holo_rows_of_natural directData 62 3 holo_dimension_code062
  intro j
  fin_cases j
  · exact holo_row_code062_index000
  · exact holo_row_code062_index001
  · exact holo_row_code062_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code062_index000 :
    MixedNaturalRow directData (62 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 62 0 400 (5,65) 1
  · change directData.mixedMaps[62]!.pairNumbers[0]! = 400
    rw [mixed_numbers_code062]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,65) 12 0 2 3 62
      masks005 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[62]!.signs[0]! = 1
    rw [mixed_signs_code062]
    decide
  · exact Or.inl rfl

theorem mixed_row_code062_index001 :
    MixedNaturalRow directData (62 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 62 1 1669 (24,61) 1
  · change directData.mixedMaps[62]!.pairNumbers[1]! = 1669
    rw [mixed_numbers_code062]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,61) 10 2 4 1 62
      masks024 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[62]!.signs[1]! = 1
    rw [mixed_signs_code062]
    decide
  · exact Or.inl rfl

theorem mixed_row_code062_index002 :
    MixedNaturalRow directData (62 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 62 2 1867 (27,58) 1
  · change directData.mixedMaps[62]!.pairNumbers[2]! = 1867
    rw [mixed_numbers_code062]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,58) 6 2 8 1 62
      masks027 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[62]!.signs[2]! = 1
    rw [mixed_signs_code062]
    decide
  · exact Or.inl rfl

theorem mixed_row_code062_index003 :
    MixedNaturalRow directData (62 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 62 3 3913 (58,27) 1
  · change directData.mixedMaps[62]!.pairNumbers[3]! = 3913
    rw [mixed_numbers_code062]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,27) 8 1 6 2 62
      masks058 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[62]!.signs[3]! = 1
    rw [mixed_signs_code062]
    decide
  · exact Or.inl rfl

theorem mixed_row_code062_index004 :
    MixedNaturalRow directData (62 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 62 4 4111 (61,24) 1
  · change directData.mixedMaps[62]!.pairNumbers[4]! = 4111
    rw [mixed_numbers_code062]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,24) 4 1 10 2 62
      masks061 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[62]!.signs[4]! = 1
    rw [mixed_signs_code062]
    decide
  · exact Or.inl rfl

theorem mixed_row_code062_index005 :
    MixedNaturalRow directData (62 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 62 5 4360 (65,5) 1
  · change directData.mixedMaps[62]!.pairNumbers[5]! = 4360
    rw [mixed_numbers_code062]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,5) 2 3 12 0 62
      masks065 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[62]!.signs[5]! = 1
    rw [mixed_signs_code062]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code062 :
    ∀ i : Fin ((mixedCoordinates directData).gram 62).dimension,
      MixedRowSound directData (62 : Fin 256) i := by
  apply mixed_rows_of_natural directData 62 6 mixed_dimension_code062
  intro j
  fin_cases j
  · exact mixed_row_code062_index000
  · exact mixed_row_code062_index001
  · exact mixed_row_code062_index002
  · exact mixed_row_code062_index003
  · exact mixed_row_code062_index004
  · exact mixed_row_code062_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
