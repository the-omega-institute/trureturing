/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart11
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart11.holo_row_code123_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code123_index000 :
    HoloNaturalRow directData (123 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 123 0 835 (sortPair 13 55) 1
  · change directData.holoMaps[123]!.pairNumbers[0]! = 835
    rw [holo_numbers_code123]
    decide
  · exact row_decode_of_list_query directData 835 (sortPair 13 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 55) 8 4 3 3 123
      masks013 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[123]!.signs[0]! = 1
    rw [holo_signs_code123]
    decide
  · exact Or.inl rfl

theorem holo_row_code123_index001 :
    HoloNaturalRow directData (123 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 123 1 1361 (sortPair 24 53) 1
  · change directData.holoMaps[123]!.pairNumbers[1]! = 1361
    rw [holo_numbers_code123]
    decide
  · exact row_decode_of_list_query directData 1361 (sortPair 24 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 53) 10 2 1 5 123
      masks024 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[123]!.signs[1]! = 1
    rw [holo_signs_code123]
    decide
  · exact Or.inl rfl

theorem holo_row_code123_index002 :
    HoloNaturalRow directData (123 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 123 2 1556 (sortPair 29 48) 1
  · change directData.holoMaps[123]!.pairNumbers[2]! = 1556
    rw [holo_numbers_code123]
    decide
  · exact row_decode_of_list_query directData 1556 (sortPair 29 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 48) 2 6 9 1 123
      masks029 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[123]!.signs[2]! = 1
    rw [holo_signs_code123]
    decide
  · exact Or.inl rfl

theorem holo_rows_code123 :
    ∀ i : Fin ((holoCoordinates directData).gram 123).dimension,
      HoloRowSound directData (123 : Fin 256) i := by
  apply holo_rows_of_natural directData 123 3 holo_dimension_code123
  intro j
  fin_cases j
  · exact holo_row_code123_index000
  · exact holo_row_code123_index001
  · exact holo_row_code123_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code123_index000 :
    MixedNaturalRow directData (123 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 123 0 926 (13,55) 1
  · change directData.mixedMaps[123]!.pairNumbers[0]! = 926
    rw [mixed_numbers_code123]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,55) 8 4 3 3 123
      masks013 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[123]!.signs[0]! = 1
    rw [mixed_signs_code123]
    decide
  · exact Or.inl rfl

theorem mixed_row_code123_index001 :
    MixedNaturalRow directData (123 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 123 1 1661 (24,53) 1
  · change directData.mixedMaps[123]!.pairNumbers[1]! = 1661
    rw [mixed_numbers_code123]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,53) 10 2 1 5 123
      masks024 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[123]!.signs[1]! = 1
    rw [mixed_signs_code123]
    decide
  · exact Or.inl rfl

theorem mixed_row_code123_index002 :
    MixedNaturalRow directData (123 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 123 2 1991 (29,48) 1
  · change directData.mixedMaps[123]!.pairNumbers[2]! = 1991
    rw [mixed_numbers_code123]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,48) 2 6 9 1 123
      masks029 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[123]!.signs[2]! = 1
    rw [mixed_signs_code123]
    decide
  · exact Or.inl rfl

theorem mixed_row_code123_index003 :
    MixedNaturalRow directData (123 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 123 3 3245 (48,29) 1
  · change directData.mixedMaps[123]!.pairNumbers[3]! = 3245
    rw [mixed_numbers_code123]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,29) 9 1 2 6 123
      masks048 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[123]!.signs[3]! = 1
    rw [mixed_signs_code123]
    decide
  · exact Or.inl rfl

theorem mixed_row_code123_index004 :
    MixedNaturalRow directData (123 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 123 4 3575 (53,24) 1
  · change directData.mixedMaps[123]!.pairNumbers[4]! = 3575
    rw [mixed_numbers_code123]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,24) 1 5 10 2 123
      masks053 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[123]!.signs[4]! = 1
    rw [mixed_signs_code123]
    decide
  · exact Or.inl rfl

theorem mixed_row_code123_index005 :
    MixedNaturalRow directData (123 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 123 5 3698 (55,13) 1
  · change directData.mixedMaps[123]!.pairNumbers[5]! = 3698
    rw [mixed_numbers_code123]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,13) 3 3 8 4 123
      masks055 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[123]!.signs[5]! = 1
    rw [mixed_signs_code123]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code123 :
    ∀ i : Fin ((mixedCoordinates directData).gram 123).dimension,
      MixedRowSound directData (123 : Fin 256) i := by
  apply mixed_rows_of_natural directData 123 6 mixed_dimension_code123
  intro j
  fin_cases j
  · exact mixed_row_code123_index000
  · exact mixed_row_code123_index001
  · exact mixed_row_code123_index002
  · exact mixed_row_code123_index003
  · exact mixed_row_code123_index004
  · exact mixed_row_code123_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
