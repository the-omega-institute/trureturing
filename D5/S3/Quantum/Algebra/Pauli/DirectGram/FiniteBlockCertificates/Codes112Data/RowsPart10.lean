/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart10
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart10.holo_row_code122_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code122_index000 :
    HoloNaturalRow directData (122 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 122 0 845 (sortPair 13 65) 1
  · change directData.holoMaps[122]!.pairNumbers[0]! = 845
    rw [holo_numbers_code122]
    decide
  · exact row_decode_of_list_query directData 845 (sortPair 13 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 65) 8 4 2 3 122
      masks013 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[122]!.signs[0]! = 1
    rw [holo_signs_code122]
    decide
  · exact Or.inl rfl

theorem holo_row_code122_index001 :
    HoloNaturalRow directData (122 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 122 1 1371 (sortPair 24 63) 1
  · change directData.holoMaps[122]!.pairNumbers[1]! = 1371
    rw [holo_numbers_code122]
    decide
  · exact row_decode_of_list_query directData 1371 (sortPair 24 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 63) 10 2 0 5 122
      masks024 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[122]!.signs[1]! = 1
    rw [holo_signs_code122]
    decide
  · exact Or.inl rfl

theorem holo_row_code122_index002 :
    HoloNaturalRow directData (122 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 122 2 1566 (sortPair 29 58) 1
  · change directData.holoMaps[122]!.pairNumbers[2]! = 1566
    rw [holo_numbers_code122]
    decide
  · exact row_decode_of_list_query directData 1566 (sortPair 29 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 58) 2 6 8 1 122
      masks029 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[122]!.signs[2]! = 1
    rw [holo_signs_code122]
    decide
  · exact Or.inl rfl

theorem holo_rows_code122 :
    ∀ i : Fin ((holoCoordinates directData).gram 122).dimension,
      HoloRowSound directData (122 : Fin 256) i := by
  apply holo_rows_of_natural directData 122 3 holo_dimension_code122
  intro j
  fin_cases j
  · exact holo_row_code122_index000
  · exact holo_row_code122_index001
  · exact holo_row_code122_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code122_index000 :
    MixedNaturalRow directData (122 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 122 0 936 (13,65) 1
  · change directData.mixedMaps[122]!.pairNumbers[0]! = 936
    rw [mixed_numbers_code122]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,65) 8 4 2 3 122
      masks013 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[122]!.signs[0]! = 1
    rw [mixed_signs_code122]
    decide
  · exact Or.inl rfl

theorem mixed_row_code122_index001 :
    MixedNaturalRow directData (122 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 122 1 1671 (24,63) 1
  · change directData.mixedMaps[122]!.pairNumbers[1]! = 1671
    rw [mixed_numbers_code122]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,63) 10 2 0 5 122
      masks024 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[122]!.signs[1]! = 1
    rw [mixed_signs_code122]
    decide
  · exact Or.inl rfl

theorem mixed_row_code122_index002 :
    MixedNaturalRow directData (122 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 122 2 2001 (29,58) 1
  · change directData.mixedMaps[122]!.pairNumbers[2]! = 2001
    rw [mixed_numbers_code122]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,58) 2 6 8 1 122
      masks029 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[122]!.signs[2]! = 1
    rw [mixed_signs_code122]
    decide
  · exact Or.inl rfl

theorem mixed_row_code122_index003 :
    MixedNaturalRow directData (122 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 122 3 3915 (58,29) 1
  · change directData.mixedMaps[122]!.pairNumbers[3]! = 3915
    rw [mixed_numbers_code122]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,29) 8 1 2 6 122
      masks058 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[122]!.signs[3]! = 1
    rw [mixed_signs_code122]
    decide
  · exact Or.inl rfl

theorem mixed_row_code122_index004 :
    MixedNaturalRow directData (122 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 122 4 4245 (63,24) 1
  · change directData.mixedMaps[122]!.pairNumbers[4]! = 4245
    rw [mixed_numbers_code122]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,24) 0 5 10 2 122
      masks063 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[122]!.signs[4]! = 1
    rw [mixed_signs_code122]
    decide
  · exact Or.inl rfl

theorem mixed_row_code122_index005 :
    MixedNaturalRow directData (122 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 122 5 4368 (65,13) 1
  · change directData.mixedMaps[122]!.pairNumbers[5]! = 4368
    rw [mixed_numbers_code122]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,13) 2 3 8 4 122
      masks065 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[122]!.signs[5]! = 1
    rw [mixed_signs_code122]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code122 :
    ∀ i : Fin ((mixedCoordinates directData).gram 122).dimension,
      MixedRowSound directData (122 : Fin 256) i := by
  apply mixed_rows_of_natural directData 122 6 mixed_dimension_code122
  intro j
  fin_cases j
  · exact mixed_row_code122_index000
  · exact mixed_row_code122_index001
  · exact mixed_row_code122_index002
  · exact mixed_row_code122_index003
  · exact mixed_row_code122_index004
  · exact mixed_row_code122_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
