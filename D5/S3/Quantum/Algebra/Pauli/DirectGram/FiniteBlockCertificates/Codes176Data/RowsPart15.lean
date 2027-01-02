/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart15
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/RowsPart15.holo_row_code191_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code191_index000 :
    HoloNaturalRow directData (191 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 191 0 436 (sortPair 6 55) 1
  · change directData.holoMaps[191]!.pairNumbers[0]! = 436
    rw [holo_numbers_code191]
    decide
  · exact row_decode_of_list_query directData 436 (sortPair 6 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 55) 12 8 3 3 191
      masks006 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[191]!.signs[0]! = 1
    rw [holo_signs_code191]
    decide
  · exact Or.inl rfl

theorem holo_row_code191_index001 :
    HoloNaturalRow directData (191 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 191 1 1401 (sortPair 25 51) 1
  · change directData.holoMaps[191]!.pairNumbers[1]! = 1401
    rw [holo_numbers_code191]
    decide
  · exact row_decode_of_list_query directData 1401 (sortPair 25 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 51) 10 10 5 1 191
      masks025 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[191]!.signs[1]! = 1
    rw [holo_signs_code191]
    decide
  · exact Or.inl rfl

theorem holo_row_code191_index002 :
    HoloNaturalRow directData (191 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 191 2 1480 (sortPair 27 49) 1
  · change directData.holoMaps[191]!.pairNumbers[2]! = 1480
    rw [holo_numbers_code191]
    decide
  · exact row_decode_of_list_query directData 1480 (sortPair 27 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 49) 6 2 9 9 191
      masks027 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[191]!.signs[2]! = 1
    rw [holo_signs_code191]
    decide
  · exact Or.inl rfl

theorem holo_rows_code191 :
    ∀ i : Fin ((holoCoordinates directData).gram 191).dimension,
      HoloRowSound directData (191 : Fin 256) i := by
  apply holo_rows_of_natural directData 191 3 holo_dimension_code191
  intro j
  fin_cases j
  · exact holo_row_code191_index000
  · exact holo_row_code191_index001
  · exact holo_row_code191_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code191_index000 :
    MixedNaturalRow directData (191 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 191 0 457 (6,55) 1
  · change directData.mixedMaps[191]!.pairNumbers[0]! = 457
    rw [mixed_numbers_code191]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,55) 12 8 3 3 191
      masks006 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[191]!.signs[0]! = 1
    rw [mixed_signs_code191]
    decide
  · exact Or.inl rfl

theorem mixed_row_code191_index001 :
    MixedNaturalRow directData (191 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 191 1 1726 (25,51) 1
  · change directData.mixedMaps[191]!.pairNumbers[1]! = 1726
    rw [mixed_numbers_code191]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,51) 10 10 5 1 191
      masks025 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[191]!.signs[1]! = 1
    rw [mixed_signs_code191]
    decide
  · exact Or.inl rfl

theorem mixed_row_code191_index002 :
    MixedNaturalRow directData (191 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 191 2 1858 (27,49) 1
  · change directData.mixedMaps[191]!.pairNumbers[2]! = 1858
    rw [mixed_numbers_code191]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,49) 6 2 9 9 191
      masks027 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[191]!.signs[2]! = 1
    rw [mixed_signs_code191]
    decide
  · exact Or.inl rfl

theorem mixed_row_code191_index003 :
    MixedNaturalRow directData (191 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 191 3 3310 (49,27) 1
  · change directData.mixedMaps[191]!.pairNumbers[3]! = 3310
    rw [mixed_numbers_code191]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,27) 9 9 6 2 191
      masks049 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[191]!.signs[3]! = 1
    rw [mixed_signs_code191]
    decide
  · exact Or.inl rfl

theorem mixed_row_code191_index004 :
    MixedNaturalRow directData (191 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 191 4 3442 (51,25) 1
  · change directData.mixedMaps[191]!.pairNumbers[4]! = 3442
    rw [mixed_numbers_code191]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,25) 5 1 10 10 191
      masks051 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[191]!.signs[4]! = 1
    rw [mixed_signs_code191]
    decide
  · exact Or.inl rfl

theorem mixed_row_code191_index005 :
    MixedNaturalRow directData (191 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 191 5 3691 (55,6) 1
  · change directData.mixedMaps[191]!.pairNumbers[5]! = 3691
    rw [mixed_numbers_code191]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,6) 3 3 12 8 191
      masks055 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[191]!.signs[5]! = 1
    rw [mixed_signs_code191]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code191 :
    ∀ i : Fin ((mixedCoordinates directData).gram 191).dimension,
      MixedRowSound directData (191 : Fin 256) i := by
  apply mixed_rows_of_natural directData 191 6 mixed_dimension_code191
  intro j
  fin_cases j
  · exact mixed_row_code191_index000
  · exact mixed_row_code191_index001
  · exact mixed_row_code191_index002
  · exact mixed_row_code191_index003
  · exact mixed_row_code191_index004
  · exact mixed_row_code191_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
